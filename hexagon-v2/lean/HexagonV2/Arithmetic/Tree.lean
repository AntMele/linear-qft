import HexagonV2.Arithmetic.Natural
import HexagonV2.Arithmetic.Compile

/-!
# Counting bits by a balanced reduction

A node representing up to 2^k flags only needs k+1 bits per word.
The two subtrees run in parallel, and each merge takes constant
depth. The total width of all nodes is linear in the leaf count.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def ones (x : I → Bool) := ∑ i, (x i).toNat

omit [DecidableEq I] in
theorem ones_bound (x : I → Bool) : ones x ≤ Fintype.card I := by
  calc
    _ ≤ ∑ _ : I, 1 := Finset.sum_le_sum (fun i _ => Bool.toNat_le _)
    _ = _ := by simp

def nodes (k : ℕ) := 4*2^k - (k+3)

theorem nodes_succ (k : ℕ) : nodes (k+1) = nodes k+nodes k+(k+2) := by
  unfold nodes
  have hh := Nat.lt_two_pow_self (n:=k)
  rw [pow_succ]
  omega

theorem relabel {A : Type} [Reg A] (e : I ≃ J) :
    Wiring (Equiv.arrowCongr e (Equiv.refl A)) := by
  rintro ⟨i,u⟩
  exact ⟨(e.symm i,u),fun _ => rfl⟩

omit [DecidableEq I] [DecidableEq J] in
theorem split_ones (e : I ≃ J ⊕ J) (x : I → Bool) :
    ones x = ones (fun i => x (e.symm (Sum.inl i))) + ones (fun i => x (e.symm (Sum.inr i))) := by
  unfold ones
  rw [← Fintype.sum_equiv e.symm (fun i => (x (e.symm i)).toNat) (fun i => (x i).toNat)
    (fun _ => rfl),Fintype.sum_sum_type]

def merge (x : Saved (k+1) × Saved (k+1)) : Saved (k+2) :=
  plus (longer x.1,longer x.2)

theorem merge_cost {C : ℕ} (hc : ∀ s, Computes (plus (s:=s)) (s*C) C) :
    Computes (merge (k:=k)) ((k+2)*(C+40)) (C+40) := by
  have h := ((longer_cost (k+1)).tensor (longer_cost (k+1))).seq (hc (k+2))
  exact h.mono (by ring_nf; omega) (by omega)

theorem tree {C : ℕ} (hc : ∀ s, Computes (plus (s:=s)) (s*C) C) (k : ℕ) :
    ∃ f : (Fin (2^k) → Bool) → Saved (k+1),
      Computes f (nodes k*(C+40)) ((k+1)*(C+40)) ∧ ∀ x, total (f x) = ones x := by
  induction k with
  | zero =>
    have hh := (start_cost 1).input (bits_layout (Word 1)).symm
    refine ⟨_,hh.mono (by simp [nodes]) (by simp),?_⟩
    intro x
    have he : (Reg.enc (A:=Word 1)).symm x = oneBit.symm (x 0) := by
      apply (Reg.enc (A:=Word 1)).injective
      rw [Equiv.apply_symm_apply]
      funext i
      have : i = 0 := by apply Fin.ext; simp
      subst i
      exact (oneBit.apply_symm_apply _).symm
    rw [he]
    simp [total,start,ones]
  | succ k ih =>
    obtain ⟨f,hf,ef⟩ := ih
    let e : Fin (2^(k+1)) ≃ Fin (2^k) ⊕ Fin (2^k) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_two])
    have hw := (relabel (A:=Bool) e).trans (split_sum _ _ Bool)
    have h := ((hf.tensor hf).input hw).seq (merge_cost hc)
    refine ⟨_,h.mono ?_ ?_,?_⟩
    · rw [nodes_succ]; exact le_of_eq (by ring)
    · rw [max_self]
      exact le_of_eq (by ring)
    · intro x
      let l := fun i => x (e.symm (Sum.inl i))
      let r := fun i => x (e.symm (Sum.inr i))
      change total (plus (longer (f l),longer (f r))) = _
      have hh : total (longer (f l)) + total (longer (f r)) = ones x := by
        rw [longer_total,longer_total,ef,ef]
        exact (split_ones e x).symm
      refine (plus_total _ _ ?_).trans hh
      rw [hh]
      exact (ones_bound x).trans_lt (by simp only [Fintype.card_fin]; gcongr <;> omega)

end HexagonV2.Arithmetic
