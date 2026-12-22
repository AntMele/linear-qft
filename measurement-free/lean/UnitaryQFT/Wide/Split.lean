import UnitaryQFT.Inner.Windows

/-! Split both arguments into equal pieces. For a fixed pair of piece positions we can use the same denominator in every row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}


abbrev Pairs (m w : ℕ) := Batch.Input (Fin m) w

def places (w h i j : ℕ) := w-(h*i+h*j)

noncomputable def piecePhase (h i j : ℕ) (x y : Word w) :=
  χ (↑((part h x.val i).val * (part h y.val j).val) : Word (places w h i j))

noncomputable def portion (h i j : ℕ) (z : Pairs m w) :=
  ∏ l, piecePhase h i j (z.1 l) (z.2 l)

theorem shrink (w v x : ℕ) :
    χ (↑(2^v*x : ℕ) : Word w) = χ (x : Word (w-v)) := by
  by_cases hv : v ≤ w
  · rw [←χ_scaled (Nat.sub_le w v),scaled,Nat.sub_sub_self hv,Nat.cast_mul,Nat.cast_pow,
      Nat.cast_ofNat]
  · have hh : (2:ℕ)^w ∣ 2^v*x := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    rw [show w-v = 0 by omega]
    have hz : (↑(2^v*x : ℕ) : Word w) = 0 := by
      exact (ZMod.natCast_eq_zero_iff _ _).mpr hh
    have hu : (x : Word 0) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by simp)
    rw [hz,hu,χ_zero,χ_zero]

theorem one_pair (x y : Word w) (hc : w ≤ h*n) :
    (∏ i : Fin n, ∏ j : Fin n, piecePhase h i.val j.val x y) = χ (x*y) := by
  let f (z : Word w) (i : Fin n) := 2^(h*i.val)*(part h z.val i.val).val
  have he (i j : Fin n) :
      piecePhase h i.val j.val x y = χ (↑(f x i*f y j) : Word w) := by
    unfold piecePhase places
    rw [←shrink]
    congr 2
    unfold f
    rw [pow_add]
    ring
  simp_rw [he,←χ_sum,←Nat.cast_sum,←mul_sum,←sum_mul]
  have hx : ∑ i, f x i = x.val := expansion x hc
  have hy : ∑ j, f y j = y.val := expansion y hc
  rw [hx,hy,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem decompose (z : Pairs m w) (hc : w ≤ h*n) :
    (∏ i : Fin n, ∏ j : Fin n, portion h i.val j.val z) = Batch.ideal z := by
  unfold portion Batch.ideal dotProduct
  rw [χ_sum]
  simp_rw [show ∀ i : Fin n, (∏ j : Fin n, ∏ l, piecePhase h i.val j.val (z.1 l) (z.2 l)) =
    ∏ l, ∏ j : Fin n, piecePhase h i.val j.val (z.1 l) (z.2 l) from fun i => prod_comm]
  rw [prod_comm]
  exact prod_congr rfl fun _ _ => one_pair _ _ hc

theorem portion_unit (h i j : ℕ) (z : Pairs m w) : ‖portion h i j z‖ = 1 := by
  simp [portion,piecePhase,norm_prod]

end Wide

end UnitaryQFT.Preprocessing.Wired
