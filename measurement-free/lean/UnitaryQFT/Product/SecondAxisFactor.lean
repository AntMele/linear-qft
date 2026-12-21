import UnitaryQFT.Product.SecondAxisMixed

/-! The sign factors and check-coordinate amplitudes do not depend on y
after reindexing. Only the difference of the two data angles remains. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate Real
variable {k C m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

theorem plane_split (a : Fin m → Fin k → ℝ) (e : Planes (Fin k) m) (x : G) :
    Mask.planeSignal a e x =
      Mask.planeSignal 0 e x * Mask.planeSignal a (fun _ _ => false) x := by
  simp only [Mask.planeSignal,Seed.amplitude,Seed.signAmplitude,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  cases Mask.planes x j i <;> cases e j i <;> simp [Seed.signTerm]

theorem plane_sub (a b : Fin m → Fin k → ℝ) (x : G) :
    Mask.planeSignal a (fun _ _ => false) x * conj (Mask.planeSignal b (fun _ _ => false) x) =
      Mask.planeSignal (a-b) (fun _ _ => false) x := by
  simp only [Mask.planeSignal,Seed.amplitude,Seed.signAmplitude,map_prod,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  cases Mask.planes x j i <;> simp [Seed.signTerm,← phase_neg,← phase_add]
  congr 1
  ring

variable (F : Seed.Family k C R)
    (a : Grid (2^m) (Fin k) → Grid (2^m) (Fin k) → Fin m → (Fin k ⊕ R) → ℝ)
    (b : Grid (2^m) (Fin k) → Planes R m → ℂ)
    (d : Grid (2^m) (Fin k) → Fin m → Fin k → ℝ)

def constantPart (z x : G) (s r : P) :=
    Mask.planeSignal 0 (Mask.left (F.guess s)) (x+Mask.translate F r) *
      Seed.amplitude (Mask.right (a z 0)) (Mask.right (F.guess s)) r

omit [DecidableEq R] in
theorem constant_norm (z x : G) (s r : P) : ‖constantPart F a z x s r‖ = 1 := by
  rw [constantPart,norm_mul,Mask.planeSignal,Mask.amplitude_unit,Mask.amplitude_unit,one_mul]

/-- The data angles depend on y, the check angles on z+y.
The data phase is symmetric in its two arguments. -/
structure Compatible : Prop where
  left : ∀ z y, Mask.left (a z y) = d y
  right : ∀ z y, Mask.right (a (z-y) y) = Mask.right (a z 0)
  symm : ∀ x y, Mask.planeSignal (d y) (fun _ _ => false) x =
    Mask.planeSignal (d x) (fun _ _ => false) y

omit [DecidableEq R] in
theorem raw_eq (h : Compatible a d) (z y x : G) (s r : P) :
    raw F a b (z-y) y s x r = constantPart F a z x s r *
      Mask.planeSignal (d (x+Mask.translate F r)) (fun _ _ => false) y * b (z-y) r := by
  have he : F.twist (a (z-y) y) (Mask.maskEquiv (Mask.translate F)) x r s =
      Mask.planeSignal (Mask.left (a (z-y) y)) (Mask.left (F.guess s)) (x+Mask.translate F r) *
      Seed.amplitude (Mask.right (a (z-y) y)) (Mask.right (F.guess s)) r :=
    Mask.amplitude_split _ _ _ _
  rw [raw,he,h.left,h.right,plane_split,h.symm,constantPart]
  ring

omit [DecidableEq R] in
theorem branch_eq (h : Compatible a d) (z t x : G) (s r q : P) :
    branch F a b z t x s r q = fun y =>
      (constantPart F a z (t+x) s r * conj (constantPart F a z t s q)) *
        (Mask.planeSignal (d (t+x+Mask.translate F r) - d (t+Mask.translate F q))
          (fun _ _ => false) y * b (z-y) r * conj (b (z-y) q)) := by
  funext y
  rw [branch,raw_eq F a b d h,raw_eq F a b d h,← plane_sub,map_mul,map_mul]
  ring

end UnitaryQFT.Product.SecondAxis
