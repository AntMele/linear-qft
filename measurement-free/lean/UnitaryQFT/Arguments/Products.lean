import UnitaryQFT.Arguments.Matrices

/-! Put all random inputs on the same side of the data register. This exposes the exact summand that the signed average needs. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

theorem reindex {A B : Type} [Reg A] [Reg B] [DecidableEq A] [DecidableEq B]
    {c : Circuit A} {f : A → ℂ} (h : Has c (diagonal f)) (e : B ≃ A) (r : Pos A ≃ Pos B)
    (hr : ∀ x i, atBit (e x) i = atBit x (r i)) :
    Has (view c r) (diagonal fun z => f (e z)) := by
  convert h.view e r hr using 1
  ext i j
  simp [diagonal_apply]

section

variable {A B D X : Type} [Reg A] [Reg B] [Reg D] [Reg X]

@[inline] def clusterW : Pos (((A × B) × D) × X) ≃ Pos (A × ((B × D) × X)) where
  toFun := Sum.elim (Sum.elim (Sum.elim (fun i => (.inl i)) (fun i => (.inr (.inl (.inl i))))) (fun i => (.inr (.inl (.inr i))))) (fun i => (.inr (.inr i)))
  invFun := Sum.elim (fun i => (.inl (.inl (.inl i)))) (Sum.elim (Sum.elim (fun i => (.inl (.inl (.inr i)))) (fun i => (.inl (.inr i)))) (fun i => (.inr i)))
  left_inv := by rintro (((i|i)|i)|i) <;> rfl
  right_inv := by rintro (i|((i|i)|i)) <;> rfl

def cluster : (A × ((B × D) × X)) ≃ (((A × B) × D) × X) where
  toFun z := (((z.1,z.2.1.1),z.2.1.2),z.2.2)
  invFun z := (z.1.1.1,((z.1.1.2,z.1.2),z.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem cluster_read (x : (A × ((B × D) × X))) (i : Pos (((A × B) × D) × X)) :
    atBit (cluster x) i = atBit x (clusterW i) := by
  rcases i with (((i|i)|i)|i) <;> rfl

end

open Encoder
variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {s l m : ℕ}

abbrev Noise (r : Reader) (n s : ℕ) := Payload (Row r n) (MaskBits r n) (Extra r n) s

def products (r : Reader) (i : Index I) (hn : 0 < i.count) (s : ℕ)
    (u : Circuit (Shift s)) : Circuit (Input I s × Noise r i.count s) :=
  view (compute r i hn s s u) clusterW

variable (M : Matrices r i α η) (hn : 0 < i.count) {u : Circuit (Shift s)}
  {f : Pair s → ℂ}

theorem Matrices.product_has (hu : Has u (diagonal f)) :
    Has (products r i hn s u)
      (diagonal fun z => sample M.G M.H M.C (Matrices.P r hn) M.E f z.2 z.1) :=
  reindex (M.computes hn hu s) cluster clusterW cluster_read

include M in
theorem Matrices.product_size (hu : Size u (m*(s+1))) :
    Size (products r i hn s u) (phaseFactor r m*i.count*(s+1)) :=
  (M.cost hn hu s).view clusterW

end Arguments

end UnitaryQFT.Preprocessing.Wired
