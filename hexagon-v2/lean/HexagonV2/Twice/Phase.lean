import HexagonV2.Twice.Normalized
import HexagonV2.Twice.Coin

/-!
# Product phase with binary workspace

The extra six bits absorb the constant in the squared joint error.
Two further bits suffice for the three errors of the label tests.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem squared_to_joint {r : ℕ} {a : ℝ} (h : a^2 ≤ 40/(2:ℝ)^(2*r+6)) :
    a ≤ 1/(2:ℝ)^r := by
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans ?_
  rw [div_pow,pow_add,mul_comm 2 r,pow_mul,one_pow]
  field_simp
  norm_num

theorem three_errors {r k : ℕ} (h : 2*r+8 ≤ k) :
    3*(1/(2:ℝ)^k) ≤ 1/(2:ℝ)^(2*r+6) := by
  calc
    _ ≤ 3*(1/(2:ℝ)^(2*r+8)) := by gcongr; norm_num
    _ ≤ _ := by
      rw [show 2*r+8 = 2*r+6+2 by omega,pow_add (2:ℝ) (2*r+6)]
      field_simp; norm_num

abbrev PhaseWork (I : Type) (s : ℕ) (B W : Type) (r : ℕ) :=
  Outer (ListWord I s) (I → B) W × Word (2*r+6+1)

def phaseStart (T : Test (ListWord I s) W) (b : B) (r : ℕ) : PhaseWork I s B W r :=
  (cleanStart T (fun _ : I => b),0)

def phase (T : Test (ListWord I s) W) (b : B) (U : Sq (Word s × B)) (r : ℕ) :
    Sq (Pair I s × PhaseWork I s B W r) :=
  ordinary (2*r+6+1) (phaseUnit T b U (2*r+6))

variable {T : Test (ListWord I s) W} {U : Sq (Word s × B)} {b : B} {d : ℝ} {r : ℕ}

theorem phase_joint (ht : T.sound (transform I s) η) (hη : 0 ≤ η) (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) d) (hm : 8*(Fintype.card I:ℝ)*d ≤ 1)
    (he : 3*η ≤ 1/(2:ℝ)^(2*r+6)) :
    IsIso (phase T b U r) ∧
    Near (phase T b U r * init _ (phaseStart T b r))
      (init _ (phaseStart T b r) * productPhase I s) (1/2^r) := by
  refine ⟨ordinary_iso (phase_iso ht hu b _),(operator_error_iff _ _ (by positivity)).mpr ?_⟩
  exact (ordinary_bound (phaseUnit T b U (2*r+6)) (productPhase I s)
    (cleanStart T (fun _ : I => b))).trans
      (squared_to_joint (phase_accuracy ht hη hu hd hm he))

theorem enough_precision {K ℓ : ℕ} (h : 4*K ≤ 2^ℓ) :
    8*(K:ℝ)*(1/(2:ℝ)^ℓ/2) ≤ 1 := by
  have he : 4*(K:ℝ) ≤ 2^ℓ := by exact_mod_cast h
  field_simp; linarith

end HexagonV2.Twice
