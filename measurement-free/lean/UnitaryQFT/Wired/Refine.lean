import UnitaryQFT.Wired.Guard
import UnitaryQFT.Bootstrap.Tables

/-! The coherent refinement and the classical simulation use the same local gate list, number of rounds and treatment of the axes. Their equality holds for every list, including inaccurate ones. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Exact Calibration
variable {s n d C p j g : ℕ}

def repeatStep (c : Circuit (Shift s)) : ℕ → Circuit (Shift s)
  | 0 => c
  | k+1 => refineOnce (repeatStep c k)

def localList (s j : ℕ) (gs : List (Gate n)) := axes (repeatStep (raw s gs) j)

theorem repeat_has {c : Circuit (Shift s)} {D : Data s}
    (hc : Has c (Calibration.matrix (value D d))) (j : ℕ) :
    Has (repeatStep c j) (Calibration.matrix (value (iterate D d j).1 (iterate D d j).2)) := by
  induction j with
  | zero => simpa only [repeatStep,iterate,cache_eq] using hc
  | succ j ih => simpa only [repeatStep,iterate,cache_eq] using refine_has ih

theorem local_has (C p j : ℕ) (gs : List (Gate n)) :
    Has (localList (side C p) j gs) (Calibration.matrix (localMean C p j gs).out.amplitude) := by
  simp only [localMean,Local.amplitude,Seed.finish_out,Seed.generate_out,Seed.tabulate]
  exact axes_has (repeat_has (raw_has _ gs) j)

def budget (k : ℕ) : ℕ → ℕ
  | 0 => k
  | j+1 => 1300000*(budget k j+2)

theorem repeat_size {c : Circuit (Shift s)} (hc : Size c (g*s)) (hs : 1 ≤ s) (j : ℕ) :
    Size (repeatStep c j) (budget g j*s) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    rw [budget,mul_assoc,add_mul]
    exact (refine_size ih).mono (by omega)

def localFactor (C j : ℕ) := 21000000*(budget (50*C) j+2)

theorem local_size (j : ℕ) (gs : List (Gate n)) (hs : 1 ≤ s) (hn : n ≤ C*s)
    (hg : gs.length ≤ C*s) : Size (localList s j gs) (localFactor C j*s) := by
  have hc := (raw_size s gs).mono (show gs.length+49*n ≤ 50*C*s by rw [mul_assoc]; omega)
  unfold localFactor
  rw [mul_assoc,add_mul]
  exact (axes_size (repeat_size hc hs j)).mono (by omega)

theorem match_table {L : Lists (side C p)} {r : Recenter.Output (side C p)}
    (h : L.Valid C) (v : Recenter.Verified C j p L r) :
    let c := localList (side C p) j L.product
    Size c (localFactor C j * side C p) ∧ Has c (Calibration.matrix r.localPhase.amplitude) ∧
    ∀ x y, ‖r.localPhase.amplitude x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*(2*Dyadic.wordWidth p)) := by
  have he := v.base.local_block
  have hf : r.localPhase = (localMean C p j L.product).out := congrArg Prod.fst v.original
  rw [hf]
  exact ⟨local_size _ _ (le_trans (by decide : 1 ≤ 3) he.bits) h.right h.prod_length,
    local_has _ _ _ _,he.accuracy⟩

end UnitaryQFT.Preprocessing.Wired
