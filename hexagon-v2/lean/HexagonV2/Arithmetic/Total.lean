import HexagonV2.Scan.Indices
import HexagonV2.Arithmetic.Threshold

/-!
# Summing short words

Keep the two summands of a carry-save representation at each internal
node and propagate carries once at the root.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Scan

theorem word_tree {C : ℕ} (hc : ∀ s, Computes (plus (s:=s)) (s*C) C) (k s : ℕ) :
    ∃ f : (Fin (2^k) → Word s) → Saved s,
      Computes f ((2*2^k-1)*s*(C+10)) ((k+1)*(C+10)) ∧ ∀ x, value (f x) = ∑ i, x i := by
  induction k with
  | zero =>
    have he : Wiring (Equiv.funUnique (Fin 1) (Word s)) :=
      fun i => ⟨(0,i),fun _ => rfl⟩
    simp only [pow_zero]
    refine ⟨_,((start_cost s).input he).mono ?_ ?_,?_⟩
    · simp; nlinarith
    · simp
    · intro x; simp [start_value]
  | succ k ih =>
    obtain ⟨f,hf,ef⟩ := ih
    let e : Fin (2^(k+1)) ≃ Fin (2^k) ⊕ Fin (2^k) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_two])
    have hw := (relabel (A:=Word s) e).trans (split_sum _ _ (Word s))
    have h := ((hf.tensor hf).input hw).seq (hc s)
    refine ⟨_,h.mono ?_ ?_,?_⟩
    · have hp : 0 < 2 ^ k := by positivity
      rw [pow_succ,show 2*(2^k*2)-1 = (2*2^k-1)+(2*2^k-1)+1 by omega]
      ring_nf; omega
    · rw [max_self]; ring_nf; omega
    · intro x
      rw [plus_value,ef,ef]
      exact (by rw [← Fintype.sum_equiv e.symm (fun i => x (e.symm i)) x
        (fun _ => rfl),Fintype.sum_sum_type]; rfl)

theorem padded_sum {m : ℕ} (x : Fin n → Word s) (h : n ≤ m) :
    (∑ i : Fin m, padded x i) = ∑ i, x i := by
  let e : Fin n ↪ Fin m := ⟨Fin.castLE h,Fin.castLE_injective h⟩
  have hh : ∀ i : Fin m, i ∈ univ → i ∉ univ.map e → padded x i = 0 := by
    intro i _ hi
    have hn : ¬ i.val < n := fun h' => hi (mem_map.mpr ⟨⟨i.val,h'⟩,mem_univ _,rfl⟩)
    simp [padded,hn]
  rw [← sum_subset (subset_univ (univ.map e)) hh,sum_map]
  apply sum_congr rfl
  intro i _
  simp [padded,e]

theorem total_cost : ∃ c : ℕ, ∀ m p : ℕ,
    Computes (fun x : Fin m → Word p => ∑ i, x i) (c*((m+1)*(p+1))) (c*(Nat.clog 2 m+p+1)) := by
  obtain ⟨C,hC⟩ := plus_cost
  refine ⟨4*C+600,?_⟩
  intro m p
  let k := Nat.clog 2 m
  have hp := pad_cost (Word p) m (2^k)
  obtain ⟨f,hf,ef⟩ := word_tree hC k p
  apply (((hp.seq hf).seq (read_cost p)).change ?_).mono
  · have hh : 2^k ≤ 2*(m+1) := (round_length m).1
    have he := Nat.mul_le_mul_right p hh
    have ht := Nat.mul_le_mul_right (p*(C+10)) (show (2*2^k-1) ≤ 4*(m+1) by omega)
    rw [width_word]
    ring_nf at he ht ⊢
    omega
  · dsimp [k]; ring_nf; omega
  · intro x
    rw [ef,padded_sum _ (Nat.le_pow_clog (by decide : 1 < 2) m)]

end HexagonV2.Arithmetic
