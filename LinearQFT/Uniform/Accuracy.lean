import LinearQFT.Uniform.Partition

/-! The integer schedule uses only a fixed number of hardwired integer
constants for a given accuracy class. All scheduling quantities that vary
with the input width are independent of real logarithms. -/

noncomputable section
namespace LinearQFT.Uniform
open Blocks Factory Scaling Circuit

variable {b n L d : ℕ} {ε : ℝ} (S : Setup)

def thresholdBits (S : Setup) (d n : ℕ) := thresholdFactor S d * bits n

def index (S : Setup) (d n : ℕ) := S.family.pick (thresholdBits S d n)
def rowCount (S : Setup) (d n : ℕ) := S.family.size (index S d n)
def batch (S : Setup) (d n : ℕ) := S.family.batch (index S d n)
def code (S : Setup) (d n : ℕ) : Decoder.Code (rowCount S d n) := S.family.code (index S d n)

theorem rows_pos (d n : ℕ) : 0 < rowCount S d n :=
  Nat.zero_lt_of_lt (S.family.size_gt _)

theorem batch_upper (d n : ℕ) :
    batch S d n ≤ batchFactor S d * bits n := by
  refine (S.family.pick_upper _).trans ?_
  rw [batchFactor,add_mul,mul_assoc]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (bits_pos _)) _

theorem batch_enough (h : Accuracy n d ε) (s : Layout (block d n) n L) :
    S.need (2*block d n) (copies L) (ε/4) ≤ batch S d n := by
  have hn := s.dimensions.2.1
  have hp := block_pos d hn
  have hl := (resources s (min_le_left _ _)).2.2
  exact (need_bound S hn h (by omega) hl).trans (S.family.pick_lower (thresholdBits S d n))

theorem integer_sizes (s : Layout (block d n) n L) :
    Sizes n (copies L) (2*block d n) (batch S d n) (factor S d) := by
  have hp := block_pos d s.dimensions.2.1
  have hl := resources s (min_le_left _ _)
  have he : block d n ≤ (d+8)*bits n := min_le_right _ _
  refine ⟨by omega,Nat.mul_pos (by decide : 0 < 4) (rows_pos S d n),
    hl.1,hl.2.1,?_,?_⟩
  · rw [factor,add_mul,mul_assoc]; omega
  · rw [factor,add_mul]; exact (batch_upper S d n).trans (Nat.le_add_left _ _)

def scheduled (s : Layout (block d n) n L) :=
  s.finish (run (code S d n) S.band (divide (copies L) (2*rowCount S d n)) s.schedule)

theorem scheduled_tp (s : Layout (block d n) n L) : (scheduled S s).TP :=
  s.finish_tp (run_tp _ _ _ _)

theorem scheduled_accuracy (h : Accuracy n d ε) (s : Layout (block d n) n L) :
    (scheduled S s).DiamondLE (fourierChannel n) (ε/2) := by
  let C := code S d n
  let B := rounds (copies L) (rowCount S d n)
  have hh := rows_pos S d n
  have hp := block_pos d s.dimensions.2.1
  have hε := h.1
  have he := batch_enough S h s
  have ht := error_budget (copies L) hh (by omega : 0 < 2*block d n)
    (by positivity : 0 < ε/4) S.decay he
  have hl : s.schedule.length ≤ B * (2*rowCount S d n) := by
    rw [s.schedule_length]; exact rounds_cover _ hh
  have hr := (interleaved_error C S.narrow B s.schedule hl).mono ht
  rw [scheduled, ← rounds_integer _ hh]
  exact (s.finish_error (run_tp _ _ _ _) hr (truncated h s) (by positivity)).mono (by linarith)

theorem scheduled_program (s : Layout (block d n) n L) :
    let p := 2*block d n
    let m := batch S d n
    Program (p+1) (scheduled S s)
      (factoryGates S.band S.family.d (copies L) m p + 3*n)
      (n+peak m p) (randomBits (copies L) m p) := by
  have hp := block_pos d s.dimensions.2.1
  let C := code S d n
  have hh := rows_pos S d n
  let B := rounds (copies L) (rowCount S d n)
  have he : B * (4*rowCount S d n) ≤ 2*s.schedule.length + 4*rowCount S d n := by
    rw [s.schedule_length]; exact rounds_cost _ hh
  have hc := run_program (by omega : 3 ≤ 2*block d n + 1) le_rfl (by omega)
    C S.band B (AllFit.schedule s (by omega) (by omega)) he
  rw [s.schedule_length,width_word] at hc
  rw [scheduled,← rounds_integer _ hh]
  exact (hc.seq (Program.coherent (output_cost s))).mono le_rfl (by
    rw [width_word, show batch S d n = 4*rowCount S d n from rfl]; omega)
    le_rfl

end LinearQFT.Uniform
