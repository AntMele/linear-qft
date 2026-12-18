import LinearQFT.Stream.Execution

/-!
Finite size choices in Lemma IV.1. Retaining the ceiling in the number of
rounds accounts for every copy of a partially used last batch.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder

def rounds (Q h : ℕ) := ⌈(Q : ℝ) / (2*h : ℕ)⌉₊

variable {Q h p w : ℕ} {ε : ℝ}

theorem rounds_eq (Q h : ℕ) :
    rounds Q h = ⌈2*(Q:ℝ) / (4*h : ℕ)⌉₊ := by
  unfold rounds
  congr 1
  push_cast
  ring

theorem rounds_cover (Q : ℕ) (hh : 0 < h) : Q ≤ rounds Q h * (2*h) := by
  have H := (div_le_iff₀ (by positivity : 0 < ((2*h : ℕ) : ℝ))).mp
    (Nat.le_ceil ((Q:ℝ) / (2*h:ℕ)))
  exact_mod_cast H

theorem rounds_le (Q : ℕ) (hh : 0 < h) : rounds Q h ≤ Q := by
  refine Nat.ceil_le.mpr ((div_le_iff₀ (by positivity : 0 < ((2*h : ℕ) : ℝ))).mpr ?_)
  exact_mod_cast (Nat.le_mul_of_pos_right Q (by omega : 0 < 2*h))

theorem rounds_cost (Q : ℕ) (hh : 0 < h) : rounds Q h * (4*h) ≤ 2*Q + 4*h := by
  have H := (lt_div_iff₀' (by positivity : 0 < ((2*h : ℕ) : ℝ))).mp
    (sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one
      (by positivity : (0:ℝ) ≤ (Q:ℝ) / (2*h : ℕ))))
  rw [mul_sub, mul_one, sub_lt_iff_lt_add, mul_comm] at H
  have H' : rounds Q h * (2*h) < Q + 2*h := by exact_mod_cast H
  rw [show 4*h = 2*h + 2*h by omega, mul_add]
  omega

def threshold (τ κ : ℝ) (p Q : ℕ) (ε : ℝ) : ℕ :=
  max ⌈2 / τ⌉₊ ⌈Real.log (4*p*((Q:ℝ)+1)/ε) / κ⌉₊

theorem error_budget (Q : ℕ) (hh : 0 < h) (hp : 0 < p) (hε : 0 < ε)
    {τ κ : ℝ} (hκ : 0 < κ) (hm : threshold τ κ p Q ε ≤ 4*h) :
    rounds Q h * roundError p (4*h) κ ≤ ε := by
  have hl := (div_le_iff₀ hκ).mp (Nat.ceil_le.mp (le_of_max_le_right hm))
  have he := (Real.log_le_iff_le_exp (by positivity)).mp hl
  have hB : (rounds Q h:ℝ) ≤ Q+1 := by exact_mod_cast (rounds_le Q hh).trans (Nat.le_succ _)
  rw [roundError, Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hε, mul_comm _ ε] at he
  rw [mul_comm _ (4*p:ℝ)]
  exact (mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 4*p)).trans he

/-- Fixed choices that do not depend on the input width or error tolerance. -/
structure Setup where
  family : Family
  band : ℕ
  positive : 0 < band
  narrow : alpha band ≤ family.tau/4

namespace Setup
variable (S : Setup)

def ofFamily (F : Family) : Setup where
  family := F
  band := (band_exists F.tau_pos).choose
  positive := (band_exists F.tau_pos).choose_spec.1
  narrow := (band_exists F.tau_pos).choose_spec.2

def κ := rate S.family.tau S.band

theorem decay : 0 < S.κ := rate_pos S.family.tau_pos S.family.tau_lt S.narrow

def need (p Q : ℕ) (ε : ℝ) := threshold S.family.tau S.κ p Q ε
def index (p Q : ℕ) (ε : ℝ) := S.family.pick (S.need p Q ε)
def rows (p Q : ℕ) (ε : ℝ) := S.family.size (S.index p Q ε)
def batch (p Q : ℕ) (ε : ℝ) := 4 * S.rows p Q ε
def code (p Q : ℕ) (ε : ℝ) : Code (S.rows p Q ε) := S.family.code (S.index p Q ε)
def count (p Q : ℕ) (ε : ℝ) := rounds Q (S.rows p Q ε)

theorem rows_pos (p Q : ℕ) (ε : ℝ) : 0 < S.rows p Q ε :=
  Nat.zero_lt_of_lt (S.family.size_gt _)

theorem lower (p Q : ℕ) (ε : ℝ) : S.need p Q ε ≤ S.batch p Q ε :=
  S.family.pick_lower _

theorem upper (p Q : ℕ) (ε : ℝ) :
    S.batch p Q ε ≤ S.family.batch 0 + S.family.ratio * S.need p Q ε :=
  S.family.pick_upper _

theorem large (p Q : ℕ) (ε : ℝ) : 2 / S.family.tau ≤ (S.batch p Q ε : ℝ) :=
  Nat.ceil_le.mp (le_of_max_le_left (S.lower p Q ε))

theorem enough (p Q : ℕ) (ε : ℝ) : Q ≤ S.count p Q ε * (2*S.rows p Q ε) :=
  rounds_cover _ (S.rows_pos _ _ _)

theorem produced (p Q : ℕ) (ε : ℝ) :
    S.count p Q ε * S.batch p Q ε ≤ 2*Q + S.batch p Q ε :=
  rounds_cost _ (S.rows_pos _ _ _)

theorem budget (Q : ℕ) (hp : 0 < p) (hε : 0 < ε) :
    S.count p Q ε * roundError p (S.batch p Q ε) S.κ ≤ ε :=
  error_budget _ (S.rows_pos _ _ _) hp hε S.decay (S.lower _ _ _)

end Setup
end LinearQFT.Factory
