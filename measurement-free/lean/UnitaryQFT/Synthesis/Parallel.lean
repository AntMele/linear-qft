import UnitaryQFT.Encoding.Physical
import UnitaryQFT.Synthesis.Block

/-!
Run the local diagonal circuit on each pair of input words. The block
ancillas are distinct for all copies, and the clean scratch space can be
reused. Reordering the registers uses only wiring.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {s g w : ℕ} {f : Pair s → ℂ}

private def arrange (e : Fin (Fintype.card I) ≃ I) (s w : ℕ) :
    (Input I s × (I → Word w)) ≃ (Fin (Fintype.card I) → Pair s × Word w) where
  toFun z i := ((z.1.1 (e i), z.1.2 (e i)), z.2 (e i))
  invFun x := ((fun i => (x (e.symm i)).1.1,fun i => (x (e.symm i)).1.2),
    fun i => (x (e.symm i)).2)
  left_inv z := by simp
  right_inv x := by simp

private theorem arrange_wire (e : Fin (Fintype.card I) ≃ I) (s w : ℕ) :
    Wiring (arrange e s w) := by
  rintro ⟨i, (j|j)⟩
  · rcases j with j|j
    · exact ⟨Sum.inl (Sum.inl (e i,j)),fun _ => rfl⟩
    · exact ⟨Sum.inl (Sum.inr (e i,j)),fun _ => rfl⟩
  · exact ⟨Sum.inr (e i,j),fun _ => rfl⟩

private theorem parallel_entry (e : Fin (Fintype.card I) ≃ I) (U : Sq (Pair s × Word w))
    (hu : zeroBlock (init (Pair s) 0) U = diagonal f) (x y : Input I s) :
    (parallel (fun _ : Fin (Fintype.card I) => U)).submatrix (arrange e s w) (arrange e s w)
      (x,zeros (I → Word w)) (y,zeros (I → Word w)) = diagonal (productOn f) x y := by
  have he (i j : Pair s) : U (i,0) (j,0) = diagonal f i j := by rw [← read_block U (0:Word w) i j,hu]
  simp only [submatrix_apply, parallel, of_apply, arrange, Equiv.coe_fn_mk,
    zeros_array,zeros_word,he]
  by_cases h : x = y
  · subst y
    simp only [diagonal_apply_eq, productOn]
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  · rw [diagonal_apply, if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, (x.1 (e i),x.2 (e i)) ≠ (y.1 (e i),y.2 (e i)) := by
      by_contra! hne
      apply h
      exact Prod.ext (funext fun j => by simpa using congrArg Prod.fst (hne (e.symm j)))
        (funext fun j => by simpa using congrArg Prod.snd (hne (e.symm j)))
    apply prod_eq_zero (mem_univ i)
    rw [diagonal_apply, if_neg hi]

theorem parallel_productOn (h : Compiles (diagonal f) g) :
    Compiles (diagonal (productOn (I:=I) f)) (Fintype.card I*g) := by
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have he : diagonal (productOn (I:=I) f) = 1 := by
      ext x y
      rw [Subsingleton.elim x y, Matrix.one_apply_eq,diagonal_apply_eq]
      simp [productOn]
    rw [he]
    exact (Compiles.of_gate Gates.skip).mono (by simp)
  | inr hi =>
    obtain ⟨w,hw,U,hU,hu⟩ := h
    let e := (Fintype.equivFin I).symm
    have hc := (Gates.array (fun _ : Fin (Fintype.card I) => U) (fun _ => hU)).view
      (arrange_wire e s w)
    exact Compiles.of_aux hc (by simpa using Nat.mul_le_mul_left (Fintype.card I) hw)
      le_rfl (Nat.le_mul_of_pos_left g Fintype.card_pos) (parallel_entry e U hu)

private theorem pair_diagonal {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
    [Reg B] [Fintype B] [DecidableEq B] {u : A → ℂ} {v : B → ℂ} {a b : ℕ}
    (hu : Compiles (diagonal u) a) (hv : Compiles (diagonal v) b) :
    Compiles (diagonal (fun z : A × B => u z.1 * v z.2)) (a+b) := by
  have ht : Compiles (onRight A (diagonal v)) b := (hv.left A).view (Wiring.comm _ _)
  rw [add_comm]
  convert ht.mul (hu.left B) using 1
  ext ⟨i,r⟩ ⟨j,t⟩
  rw [separate_entry]
  by_cases h : i = j <;> by_cases he : r = t <;> simp [h,he]

/-- Every input, encoding and compensating pair uses one copy of the
same circuit. This includes the case of empty index sets. -/
theorem parallel_local (h : Compiles (Matrix.diagonal f) g) :
    Compiles (Matrix.diagonal (localProduct (I:=I) (J:=J) (K:=K) f))
      ((Fintype.card I + Fintype.card J + Fintype.card K)*g) := by
  rw [add_mul,add_mul]
  exact pair_diagonal (pair_diagonal (parallel_productOn (I:=I) h)
    (parallel_productOn (I:=J) h)) (parallel_productOn (I:=K) h)

end UnitaryQFT.Encoding
