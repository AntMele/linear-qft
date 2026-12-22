import UnitaryQFT.Tiles.Average

/-! Two exact factors of 63/64 bring the corrected overlap to the common scale expected by the final amplification circuit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

open Layer
variable {u : Correction.Settings}

def exactScale (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Block (fun _ : A => 63/64) 2200000 := by
  let z := Wires.root (A × Word 6)
  let a := Block.test (z.snd.project (wordOrder _) (isZero 6)).inv
  refine ((a.average (wordOrder 6)).same (v:=fun _ => 63/64) ?_).bound (by decide)
  intro x
  change avg (fun y : Word 6 => if !decide (y=0) then (1:ℂ) else 0) = _
  have he (y : Word 6) : (if !decide (y=0) then (1:ℂ) else 0) =
      (if y = 0 then 0 else 1) := by by_cases h : y = 0 <;> simp [h]
  simp only [he,toss];ring

def budgetCost (u : Correction.Settings) := 4400000 + avgCost u
noncomputable def multiplier (p m : ℕ) := (63/64:ℂ)^2 * factor p m

def scaled (e : Pos A ≃ Fin a) (f : Wide.Ready u p) (m : ℕ) :
    Wide.Net (fun _ : A => multiplier p m) (repeats u * Correction.tol (Wide.divisor u) p)
      (budgetCost u*2^p) := by
  let t := (exactScale A).prod (exactScale A)
  refine Wide.Net.bound (Wide.Net.same (attach t (average A f m) e)
    (fun _ => (congrArg (· * factor p m) (sq (63/64:ℂ))).symm)) le_rfl ?_
  rw [budgetCost,add_mul]
  have h : 0 < 2^p := by positivity
  omega

theorem scalar_error (hp : 16 ≤ p) (hm : m ≤ 2^p) :
    ‖multiplier p m * wordScale (Dyadic.wordWidth p) m - targetScale‖ ≤
      (2:ℝ)^2*(2^p)^2 * Correction.tol 1 p := by
  let x := factor p m * (1-(loss (Dyadic.wordWidth p):ℂ))^m - 63/64
  have he : ‖x‖ ≤ _ := Crossing.normalize (shape hp).toReady (Sampling.budget (by omega)) hm
  let z : ℂ := 7/8*(63/64)^2
  have hz : ‖z‖ ≤ 1 := by norm_num [z,norm_mul,norm_div,norm_pow]
  rw [show multiplier p m * wordScale (Dyadic.wordWidth p) m - targetScale = z*x from by
    unfold multiplier wordScale targetScale targetOverlap z x;ring,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans he

theorem scale_bound (q m : ℕ) : ‖wordScale q m‖ ≤ 1 := by
  rw [wordScale,norm_mul]
  exact mul_le_one₀ (by norm_num) (norm_nonneg _) (Crossing.overlap_le q m)

noncomputable def overhead (u : Correction.Settings) (p : ℕ) :=
  repeats u * Correction.tol (Wide.divisor u) p + (2:ℝ)^2*(2^p)^2 * Correction.tol 1 p

def adjust (e : Pos A ≃ Fin a) (f : Wide.Ready u p) (m : ℕ) (c : Circuit A) :=
  Wired.seq c (scaled e f m).circuit

theorem adjust_size {c : Circuit A} (e : Pos A ≃ Fin a) (f : Wide.Ready u p) (m : ℕ)
    (hc : Size c g) : Size (adjust e f m c) (g+budgetCost u*2^p) :=
  hc.seq (scaled e f m).cost

theorem adjust_ok {c : Circuit A} {X : Sq A} (e : Pos A ≃ Fin a) (f : Wide.Ready u p)
    (hm : m ≤ 2^p) (hi : IsIso X)
    (hc : Close c (wordScale (Dyadic.wordWidth p) m • X) δ) :
    Close (adjust e f m c) (targetScale • X) (δ+overhead u p) := by
  have h := hc.scale hi (scale_bound _ _) (of_diagonal (scaled e f m).works)
  rw [overhead,←add_assoc]
  exact h.change hi (scalar_error f.width_ok.large hm)

end Tiles

end UnitaryQFT.Preprocessing.Wired
