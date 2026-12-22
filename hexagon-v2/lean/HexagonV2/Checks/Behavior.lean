import HexagonV2.Checks.Circuit

/-!
# The exact zero block in the Fourier basis

Off-diagonal entries vanish. On each diagonal entry the check accepts
with the probability of a classical threshold test on independent bits.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

variable {B : Type} [DecidableEq B] [Fintype B] [DecidableEq I] [DecidableEq J]

def chances (E : Matrix J I ℤ) (b : B) (U : Sq (Word s × B))
    (x y : ListWord I s) : J → ℝ :=
  fun j => agree (coordinates (qft s) U) b (encode E x j) (encode E y j)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem chances_mem (E : Matrix J I ℤ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) (x y : ListWord I s) (j : J) :
    chances E b U x y j ∈ Set.Icc (0:ℝ) 1 :=
  entry_unit (coordinates_iso (qft_iso _) hu) _ _

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem chances_wrong (E : Matrix J I ℤ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) {d : ℝ} (hd : Near (U * init _ b) (init _ b * qft s) d)
    (x y : ListWord I s) (j : J) (c : Bool)
    (hc : c ≠ truth (encode E x) (encode E y) j) : probability (chances E b U x y j) c ≤ 2*d := by
  have he := agree_near (coordinates_iso (qft_iso _) hu)
    (coordinates_near (qft_iso _) hd) (encode E x j) (encode E y j)
  unfold chances probability
  by_cases ha : encode E x j = encode E y j
  · have hb : c = true := by cases c <;> simp [truth,ha] at hc ⊢
    rw [hb,if_pos rfl]
    rw [if_pos ha] at he
    linarith [(abs_le.mp he).1]
  · have hb : c = false := by cases c <;> simp [truth,ha] at hc ⊢
    rw [hb,if_neg (by decide : false ≠ true)]
    rw [if_neg ha,sub_zero] at he
    exact (le_abs_self _).trans he

omit [DecidableEq I] in
theorem accepted (E : Matrix J I ℤ) (t : ℕ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) (x y : ListWord I s) :
    (∑ w, if accept t (encode E y) b w then
      ‖bundle (fun j => response b U (encode E x j)) w‖^2 else 0) =
      threshold t (chances E b U x y) := by
  simpa only [accept,decide_eq_true_eq,response_agree,chances] using
    accept_mass t (fun j => response b U (encode E x j))
      (fun _ => response_len b hu _) (fun j => (encode E y j,b))

theorem diagonal_check (E : Matrix J I ℤ) (t : ℕ) (b : B) {U : Sq (Word s × B)}
    (hu : IsIso U) (y : ListWord I s) :
    (transform I s)ᴴ * zeroBlock (checkInit I J s b) (check E t b U y) * transform I s =
      diagonal (fun x => (threshold t (chances E b U x y) : ℂ)) := by
  rw [compressed,block_change]
  have h := filter_diagonal (transform_iso (I:=I) (s:=s))
    (compareAll E b U * transform I s) (fun x => bundle (fun j => response b U (encode E x j)))
    (fun z v x => compare_entries E b U z x v) (accept t (encode E y) b)
  simp_rw [accepted E t b hu] at h
  exact h

end HexagonV2.Checks
