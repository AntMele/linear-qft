import UnitaryQFT.Product.RepresentTransfer
import UnitaryQFT.Product.FixedTrial

/-! Apply the change of modulus to the two arrays of the cyclic trial.
The two tail estimates use normalized averages over all valid shifts,
whereas the circuit itself uses only fair bits. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT Cyclic Cyclic.Modular Cyclic.Fixed
variable {m p k a j e l g s : ℕ}

theorem shift_room {C : Type} [Fintype C]
    (hs : 4 ≤ s) (hp : 8*(Nat.log 2 s+1) ≤ p)
    (hb : Cyclic.Fixed.bits p a j C ≤ 1024*s) :
    256 * positions (span a j) C ≤ 2^p := by
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^2 ≤ s from hs)
  have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  calc
    _ ≤ 256 * Cyclic.Fixed.bits p a j C := Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p))
    _ ≤ 256 * (1024*2^(Nat.log 2 s+1)) :=
      Nat.mul_le_mul_left _ (hb.trans (Nat.mul_le_mul_left _ he.le))
    _ = 2^(18+(Nat.log 2 s+1)) := by rw [pow_add 2 18,← mul_assoc]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

abbrev Double (p k a j : ℕ) := ArrayWords (2*p) k a j

theorem masked [NeZero p] (hp : m+1+1 = 2^p)
    (hsize : 256 * positions (span a j) (Coord k) ≤ 2^p)
    (H : Double p k a j → Double p k a j → ℂ)
    (hH : ∀ x y, ‖H x y‖ ≤ 1) (hnear : ∀ x y, ‖H x y - 1‖ ≤ 1/8)
    (hS : ∀ y : ArrayGrid m k a j,
      tail (support (m+1) p (Cyclic.threshold k) (span a j) (Cyclic.Fixed.bits p a j (Coord k) / firstLoss k e)
        (Coord k)) (fun x => residual p H x y) ≤ 1/(2:ℝ)^(l+3))
    (hT : ∀ x : ArrayGrid m k a j,
      tail (support (m+1) p (Cyclic.threshold k) (span a j) (Cyclic.Fixed.bits p a j (Coord k) / (2*Cyclic.Fixed.loss k))
        (Coord k)) (residual p H x) ≤ 1/(2:ℝ)^(l+3+Cyclic.Fixed.bits p a j (Coord k)/e))
    {U : Sq (Double p k a j × Double p k a j)} (hu : Compiles U g)
    (hc : ∀ x y, ‖U (x,y) (x,y) - wave x y * H x y‖ ≤ 1/(2:ℝ)^(l+3)) :
    Masked m p k a j e l (g + 7000*Cyclic.Fixed.bits p a j (Coord k) + 14) := by
  have hi : 256 * Fintype.card (Fin (positions (span a j) (Coord k))) ≤ 2^p :=
    by rwa [Fintype.card_fin]
  obtain ⟨V,hV,hv⟩ := transfer hp hu hc
  rw [Fintype.card_fin,mul_assoc 7000] at hV
  refine ⟨retained p H,V,hV,retained_bound hp hH,retained_near hp hi hnear,
    fun y => ?_,fun x => ?_,hv⟩
  · exact (tail_contract hp _ (fun x => residual p H x y)).trans (hS y)
  · exact (tail_contract hp _ (residual p H x)).trans (hT x)

end UnitaryQFT.Product.Represent
