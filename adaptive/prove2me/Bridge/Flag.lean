import Bridge.Output

/-!
Use one extra reference bit to test both off-diagonal blocks of a pure state.
Pairing the two blocks with M and Mᴴ avoids losing a factor of two.
-/
noncomputable section
namespace LinearQFT.Bridge
open Matrix
variable {A R : Type} [Fintype A] [Fintype R]

private def halfVec (z : Ket (A × R × Bool)) (b : Bool) : Ket (A × R) :=
  fun i => z (i.1,i.2,b)

def flag (x y : Ket (A × R)) : Ket (A × R × Bool) :=
  fun i => if i.2.2 then y (i.1,i.2.1) else x (i.1,i.2.1)

private theorem half_len (z : Ket (A × R × Bool)) :
    len z ^ 2 = len (halfVec z false) ^ 2 + len (halfVec z true) ^ 2 := by
  simp only [len_sq,Fintype.sum_prod_type, Fintype.sum_bool,halfVec,Finset.sum_add_distrib,add_comm]

theorem flag_len (x y : Ket (A × R)) :
    len (flag x y) ^ 2 = len x ^ 2 + len y ^ 2 := half_len _

def offDiag (M : Sq (A × R)) : Sq (A × R × Bool) :=
  Matrix.of fun ⟨i,r,b⟩ ⟨j,s,c⟩ => if b = c then 0 else
    if b then Mᴴ (i,r) (j,s) else M (i,r) (j,s)

private theorem action (M : Sq (A × R)) (z : Ket (A × R × Bool)) (b : Bool) :
    halfVec (offDiag M *ᵥ z) b = (if b then Mᴴ else M) *ᵥ halfVec z (!b) := by
  ext ⟨i,r⟩
  cases b <;> simp [halfVec, offDiag, mulVec, dotProduct, Fintype.sum_prod_type]

theorem offDiag_op {M : Sq (A × R)} (hM : OpLE M 1) : OpLE (offDiag M) 1 := by
  intro z
  rw [one_mul, ← sq_le_sq₀ (len_nonneg _) (len_nonneg _), half_len, half_len, action, action]
  have h₀ := hM (halfVec z true)
  have h₁ := hM.adjoint zero_le_one (halfVec z false)
  rw [one_mul] at h₀ h₁
  rw [add_comm (len (halfVec z false) ^ 2)]
  exact add_le_add (pow_le_pow_left₀ (len_nonneg _) h₀ 2) (pow_le_pow_left₀ (len_nonneg _) h₁ 2)

private theorem halves (z w : Ket (A × R × Bool)) :
    star z ⬝ᵥ w = star (halfVec z false) ⬝ᵥ halfVec w false +
      star (halfVec z true) ⬝ᵥ halfVec w true := by
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,Fintype.sum_bool,halfVec,
    Finset.sum_add_distrib,add_comm]

private theorem weighted (M : Sq (A × R)) (z : Ket (A × R × Bool)) :
    (offDiag M * pureState z).trace =
      star (halfVec z false) ⬝ᵥ (M *ᵥ halfVec z true) +
      star (star (halfVec z false) ⬝ᵥ (M *ᵥ halfVec z true)) := by
  rw [pureState, mul_vecMulVec, trace_vecMulVec,dotProduct_comm,halves,action,action]
  change _ + star (halfVec z true) ⬝ᵥ (Mᴴ *ᵥ halfVec z false) = _
  rw [dotProduct_mulVec (star (halfVec z true)), ← star_mulVec]
  simp [dotProduct,star_sum,mul_comm]

variable [DecidableEq R]

private theorem half_evolve (U : Sq A) (z : Ket (A × R × Bool)) (b : Bool) :
    halfVec (onLeft U (R × Bool) *ᵥ z) b = onLeft U R *ᵥ halfVec z b := by
  ext ⟨i,r⟩
  simp only [halfVec,onLeft_mulVec]

theorem flag_test (F : Process A A) (M : Sq (A × R)) (x y : Ket (A × R)) :
    (offDiag M * (F.withRef (R × Bool)).act (pureState (flag x y))).trace =
      star x ⬝ᵥ ((F.withRef R).dual M *ᵥ y) +
      star (star x ⬝ᵥ ((F.withRef R).dual M *ᵥ y)) := by
  simp only [Process.act, Process.dual, Process.withRef, Matrix.mul_sum, trace_sum,
    pure_evolve,weighted,half_evolve, sum_mulVec, dotProduct_sum, ← mulVec_mulVec,
    star_sum, Finset.sum_add_distrib]
  have term (U : Sq (A × R)) :
      star (U *ᵥ x) ⬝ᵥ (M *ᵥ (U *ᵥ y)) = star x ⬝ᵥ (Uᴴ *ᵥ (M *ᵥ (U *ᵥ y))) := by
    rw [dotProduct_mulVec (star x), ← star_mulVec]
  simp only [show halfVec (flag x y) false = x from rfl,
    show halfVec (flag x y) true = y from rfl, term]
  rfl

end LinearQFT.Bridge
