import HexagonV2.Erase.Reader

/-!
# Clearing the original register

The bitwise XOR in the reader circuit zeros the old register exactly on correct
estimates. Compute the matrix element from input x to output zero
before undoing the label reader.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open LinearQFT.Circuit

variable [Reg A]

omit [Fintype A] [DecidableEq A] in
theorem xor_twice (x y : A) : xorSubset univ (xorSubset univ x y) y = x := by
  apply bit_ext
  intro i
  simp

def xorEstimate (f : B → A) : Equiv.Perm (B × A) where
  toFun p := (p.1,xorSubset univ p.2 (f p.1))
  invFun p := (p.1,xorSubset univ p.2 (f p.1))
  left_inv _ := Prod.ext rfl (xor_twice _ _)
  right_inv _ := Prod.ext rfl (xor_twice _ _)

def clear (U : Sq B) (f : B → A) :=
  onLeft Uᴴ A * perm (xorEstimate f) * onLeft U A

theorem clear_iso {U : Sq B} (h : IsIso U) (f : B → A) : IsIso (clear U f) :=
  (((adj_iso h).onLeft _).mul (perm_iso _)).mul (h.onLeft _)

omit [Reg A] in
theorem slice_entry (V : Sq (B × A)) (x y : A) (b c : B) :
    ((init B y)ᴴ * V * init B x) c b = V (c,y) (b,x) := by
  simp [Matrix.mul_apply, init, appendKet, Fintype.sum_prod_type, ite_mul, mul_ite,
    apply_ite (starRingEnd ℂ)]

theorem zeros_test (f : B → A) (x : A) :
    (init B (zeros A))ᴴ * perm (xorEstimate f) * init B x =
      diagonal (fun i => if decide (f i=x) then (1:ℂ) else 0) := by
  ext i j
  rw [slice_entry]
  by_cases h : i=j
  · subst i
    have ht : zeros A = xorSubset univ x (f j) ↔ f j = x := by
      constructor
      · intro h
        have he := congrArg (fun z => xorSubset univ z (f j)) h
        exact (xorSubset_zero _).symm.trans (he.trans (xor_twice _ _))
      · rintro rfl
        exact (xorSubset_again _).symm
    simp [perm,xorEstimate,diagonal,ht]
  · simp [perm,xorEstimate,diagonal,h]

theorem clear_filter (U : Sq B) (f : B → A) (x : A) :
    (init B (zeros A))ᴴ * clear U f * init B x =
      filterBlock (fun j => decide (f j=x)) U := by
  rw [filterBlock,← zeros_test,clear]
  simp only [Matrix.mul_assoc,extend_init]
  simp only [← Matrix.mul_assoc,init_onLeft]

theorem erase_filter (U : Sq (A × B)) (g : B → A) (b : B) (x : A) :
    (init A b)ᴴ * ((init (A × B) (zeros A))ᴴ * clear U (fun p => g p.2) * init (A × B) x) *
      init A b =
      filterBlock (fun j => decide (g j.2=x)) (U * init A b) := by
  rw [clear_filter]
  simp only [filterBlock,conjTranspose_mul,Matrix.mul_assoc]

end HexagonV2.Erase
