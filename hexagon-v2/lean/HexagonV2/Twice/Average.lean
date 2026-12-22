import HexagonV2.Twice.Mean
import HexagonV2.Twice.First

/-!
# Averaging the first check coherently

Apply the first circuit to a uniform superposition of labels. On
taking the overlap with Fourier label y, its phase cancels for every
label. Only the mean probability of the first preparation remains.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


variable {V : Sq (ListWord I s × B)} {T : Test (ListWord I s) W}

def superpose (T : Test (ListWord I s) W) (b : B) (V : Sq (ListWord I s × B))
    (y : ListWord I s) :=
  select (fun x => first T b V x y) * onLeft (plusWords I s) (Space (ListWord I s) B W)

theorem superpose_iso (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (y : ListWord I s) : IsIso (superpose T b V y) :=
  (select_iso (fun x => first_iso ht b hv x y)).mul (plus_iso.onLeft _)

theorem cancel_entry (x y : ListWord I s) (z : ℂ) :
    conj (transform I s x y) * (plusWords I s x 0 * z) =
      (Fintype.card (ListWord I s) : ℂ)⁻¹ * (conj (wave x y) * z) := by
  have he : wave x y * conj (wave x y) = 1 := by rw [mul_comm,Complex.conj_mul',wave_norm]; simp
  rw [← cancellation x y, mul_assoc _ (wave x y),← mul_assoc (wave x y),he,one_mul,mul_assoc]

theorem remove_phase {w z : ℂ} {r : ℝ} (hw : ‖w‖ = 1) (h : ‖z - w * ↑r‖ ≤ η) :
    ‖conj w * z - ↑r‖ ≤ η := by
  have hc : conj w * w = 1 := by rw [Complex.conj_mul',hw]; simp
  rw [show conj w * z - ↑r = conj w * (z - w * ↑r) by
    rw [mul_sub,← mul_assoc,hc,one_mul],norm_mul,RCLike.norm_conj,hw,one_mul]
  exact h

theorem average_overlap (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (y : ListWord I s) :
    ‖amplitudes (transform I s) (ready T b) (superpose T b V y) y (0,ready T b) -
      ↑(avg (weight b V))‖ ≤ η := by
  rw [amplitudes_entry,superpose]
  simp_rw [select_after,cancel_entry]
  rw [← mul_sum]
  exact mean_bound (fun x => remove_phase (wave_norm x y) (first_check ht b hv x y))

theorem average_square (ht : T.sound (transform I s) η) (b : B) (hv : IsIso V)
    (y : ListWord I s) :
    |‖amplitudes (transform I s) (ready T b) (superpose T b V y) y (0,ready T b)‖^2 -
      avg (weight b V)^2| ≤ 2*η := by
  refine square_bound ?_ (avg_mem (weight_mem b hv)) (average_overlap ht b hv y)
  rw [amplitudes_coordinate]
  exact (entry_unit (coordinates_iso transform_iso (superpose_iso ht b hv y)) _ _).2

end HexagonV2.Twice
