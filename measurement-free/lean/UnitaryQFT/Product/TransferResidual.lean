import UnitaryQFT.Product.TransferSlice

/-! Appendix G.4. Uniform tail bounds for the circuit residual after
changing the modulus in both arguments. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic Residual Represent
open scoped Classical ComplexConjugate
variable {M p D n r t : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

theorem residual_left (H : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ) (y : Grid M I) :
    (fun x => Represent.residual p H x y) = (fun x =>
    (∑ u, slice (fun X => H X (sampleY p u y)) 1 (fun i => delta (u i) (y i)) x) /
      Fintype.card (Grid M I)) := by
  funext x
  simp only [Represent.residual,slice,Nat.cast_one,one_mul,← sum_div,div_div,
    sq]
  rw [sum_comm]
  refine congrArg (fun z : ℂ => z / ((Fintype.card (Grid M I):ℂ) * Fintype.card (Grid M I))) ?_
  refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  have hc : (∑ i, (delta (t i) (x i):ℝ) * (delta (u i) (y i):ℝ)) =
      ∑ i, (delta (u i) (y i):ℝ) * (delta (t i) (x i):ℝ) :=
    sum_congr rfl fun _ _ => mul_comm _ _
  rw [hc]

theorem residual_right (H : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ) (x : Grid M I) :
    Represent.residual p H x = (fun y =>
    (∑ t, slice (H (sampleX p t x)) (2^p+1) (fun i => delta (t i) (x i)) y) /
      Fintype.card (Grid M I)) := by
  funext y
  simp only [Represent.residual,slice,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,← sum_div,
    div_div,sq]
  rfl

theorem left_tail (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {S : Finset (Grid M I)} (hS : ∀ v, ∑ i, count p D (v i) ≤ r+t → v ∈ S)
    {H : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ} {ε : ℝ}
    (hm : ∀ Y, ∑ u, ‖coeff (fun X => H X Y) u‖ ≤ 1)
    (ht : ∀ Y, tail (Mask.sparse (2*p) I (dim D) r) (fun X => H X Y) ≤ ε)
    (y : Grid M I) :
    tail S (fun x => Represent.residual p H x y) ≤ ε + penalty D (Fintype.card I) t := by
  rw [residual_left]
  refine tail_average S (fun u => slice (fun X => H X (sampleY p u y)) 1
    (fun i => delta (u i) (y i))) ?_
  intro u
  exact (slice_tail hp hD hw (fun i => delta_abs _ _) (Or.inl rfl) hS
    (hm _)).trans (add_le_add (ht _) le_rfl)

theorem right_tail (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {S : Finset (Grid M I)} (hS : ∀ v, ∑ i, count p D (v i) ≤ r+t → v ∈ S)
    {H : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ} {ε : ℝ}
    (hm : ∀ X, ∑ u, ‖coeff (H X) u‖ ≤ 1)
    (ht : ∀ X, tail (Mask.sparse (2*p) I (dim D) r) (H X) ≤ ε)
    (x : Grid M I) :
    tail S (Represent.residual p H x) ≤ ε + penalty D (Fintype.card I) t := by
  rw [residual_right]
  refine tail_average S (fun t => slice (H (sampleX p t x)) (2^p+1)
    (fun i => delta (t i) (x i))) ?_
  intro u
  exact (slice_tail hp hD hw (fun i => delta_abs _ _) (Or.inr rfl) hS
    (hm _)).trans (add_le_add (ht _) le_rfl)

end UnitaryQFT.Product.Transfer
