import HexagonV2.Depth.Continuous

/-!
# Extracting a local unitary on a register of physical wires

Fixing the complementary bits to zero gives the local matrix. Support
makes that same matrix act on every value of the complement and kills
all cross terms. Its Gram matrix is the identity by restriction of the
full Gram matrix.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

variable {S : Finset (Fin w)} {U : Sq (Precision.Bits w)}

def partition (S : Finset (Fin w)) :
    Precision.Bits w ≃ ((↥S → Bool) × ({i // i ∉ S} → Bool)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => Bool)

def pad (S : Finset (Fin w)) (x : ↥S → Bool) : Precision.Bits w :=
  (partition S).symm (x,fun _ => false)

/-- The submatrix with every other wire fixed to zero. -/
def restrictTo (S : Finset (Fin w)) (U : Sq (Precision.Bits w)) : Sq (↥S → Bool) :=
  U.submatrix (pad S) (pad S)

private def clearWith (S : Finset (Fin w)) (x : Precision.Bits w) (i : Fin w) :=
  if i ∈ S then false else x i

private theorem clear_eq {x y : Precision.Bits w}
    (h : (partition S x).2 = (partition S y).2) :
    mix (clearWith S x) y = pad S (partition S y).1 := by
  apply (partition S).injective
  rw [pad,Equiv.apply_symm_apply]
  apply Prod.ext
  · funext i
    change mix (clearWith S x) y i.val = y i.val
    simp [clearWith,i.property]
  · funext i
    have hh : x i.val = y i.val := congrFun h i
    change mix (clearWith S x) y i.val = false
    simp [clearWith,i.property,hh]

theorem reconstruct (h : Supported S U) :
    (onLeft (restrictTo S U) ({i // i ∉ S} → Bool)).submatrix (partition S) (partition S) = U := by
  ext x y
  rw [submatrix_apply]
  change onLeft _ _ ((partition S x).1,(partition S x).2)
    ((partition S y).1,(partition S y).2) = _
  rw [onLeft_apply]
  split
  · rename_i he
    rw [restrictTo,submatrix_apply,← clear_eq (x:=x) rfl,← clear_eq he]
    exact h.shift (clearWith S x) (by intro i hi; simp [clearWith,hi]) _ _
  · rename_i he
    by_contra hn
    exact he (funext fun i => h.fixed _ _ (Ne.symm hn) i.val i.property)

private theorem gram_left {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y] (M : Sq X) :
    (onLeft M Y)ᴴ * onLeft M Y = onLeft (Mᴴ * M) Y := by
  unfold onLeft kronecker
  rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul]

theorem restrict_iso (hs : Supported S U) (hu : IsIso U) : IsIso (restrictTo S U) := by
  have hh := hu.gram
  rw [← reconstruct hs,conjTranspose_submatrix,submatrix_mul_equiv,gram_left] at hh
  apply isIso_gram
  ext x y
  have hxy := congrArg (fun M : Sq (Precision.Bits w) => M (pad S x) (pad S y)) hh
  simpa [pad,submatrix_apply,onLeft_apply,Matrix.one_apply] using hxy

/-- This construction works for any unitary with support on at most two wires. -/
def realize (hs : Supported S U) (hu : IsIso U) (hc : S.card ≤ 2) : AnyGate w :=
  ⟨S,hc,restrictTo S U,restrict_iso hs hu⟩

theorem realize_action (hs : Supported S U) (hu : IsIso U) (hc : S.card ≤ 2) :
    (realize hs hu hc).action = U := reconstruct hs

end HexagonV2.Continuous
