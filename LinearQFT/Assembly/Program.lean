import LinearQFT.Assembly.Routing
import LinearQFT.Uniform.Results

/-! The addressed instruction sequences for the integer schedule. -/

noncomputable section
namespace LinearQFT.Assembly
open Blocks Circuit Factory DecodeRAM Scaling Uniform

variable {b n L d p h : ℕ} (S : Setup) (E : Decoder.Explicit S.family)

def fullTraces (s : Layout b n L) (h w d D : ℕ) (a : Mem) : Traces :=
  follow (runTraces (2*b) h w d D a (divide (copies L) (2*h)) (jobs data s))
    (fixed (routingTape data s))

def scheduleTraces (s : Layout (block d n) n L) :=
  fullTraces s (rowCount S d n) S.band S.family.d S.family.D (E.tables (thresholdBits S d n))

def instructions (d n : ℕ) (hn : 0 < n) := scheduleTraces S E (layout d n hn)

theorem scheduled_physical (s : Layout (block d n) n L) :
    let T := pool (2*block d n) (rowCount S d n)
    Realizes T T (word data n) (word data n) (scheduled S s) (scheduleTraces S E s) := by
  have hh := run_correct (Aligned.schedule data s) (code S d n) S.band
    (divide (copies L) (2*rowCount S d n)) (E.tables_correct (thresholdBits S d n))
  exact hh.seq (Exec.coherent (routing_correct data s)).fixed

theorem finite_budget (s : Layout (block d n) n L) :
    let p := 2*block d n
    let m := batch S d n
    Within (p+1) (factoryGates S.band S.family.d (copies L) m p + randomBits (copies L) m p + 3*n)
      (scheduleTraces S E s) := by
  have hb := block_pos d s.dimensions.2.1
  have hh := rows_pos S d n
  have hB := rounds_cost (copies L) hh
  rw [rounds_integer _ hh] at hB
  have hc := run_budget (P := 2*block d n+1) le_rfl (by omega) (by omega)
    (Aligned.schedule data s).small (rowCount S d n) S.band S.family.d S.family.D
    (E.tables (thresholdBits S d n)) _ _ hB
  exact hc.seq (Within.one (routing_budget data s))

def recordFactor (S : Setup) (d : ℕ) := gateFactor S d + coinFactor S d

theorem scaled_budget (s : Layout (block d n) n L) (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    Within (2*block d n+1) (recordFactor S d*n) (scheduleTraces S E s) := by
  have hs := integer_sizes S s
  apply (finite_budget S E s).enlarge
  have hg := hs.gates h2 h3 S.band S.family.d
  have hc := hs.coins h2
  rw [recordFactor,gateFactor,coinFactor,add_mul,add_mul]
  omega

theorem assembled (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    let U := pool (2*block d n) (rowCount S d n)
    let X := word data n
    ∃ t, Exec U U X X (channel S d n hn) t ∧
      ∀ o, t o ∈ instructions S E d n hn ∧ Fits (U ∪ Set.range X) (t o) ∧
        Budget (2*block d n+1) (recordFactor S d*n) (t o) :=
  (scheduled_physical S E (layout d n hn)).certified (data_free _ _ _)
    (scaled_budget S E (layout d n hn) h2 h3)

end LinearQFT.Assembly
