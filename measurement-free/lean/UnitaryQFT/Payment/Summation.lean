import UnitaryQFT.Payment.Average

/-! Only accepted multiplicities contribute. Averaging the uniform error estimate over the original random choices avoids a factor growing with the number of terms. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Payment

open Checks BitPlans BitPlans.Code Order Routing Drawing Multiplicity Sampling
open Distant renaming Counts → Dims
open BitPairs (Streams)
variable {p q w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf Aligned.levelOf Select.smallWidth Select.cutoff


attribute [local irreducible] Routing.width

abbrev Sample (c : Compact.Machine) (p : ℕ) := Choices p × Extras c p

def allowed (h : Aligned.Ready c p) (u : Choices p) :=
  Multiplicity.passed h.counts.groups u && Distant.fits (proposal u).1

noncomputable section

def selected (h : Aligned.Ready c p) (f : Pairing p → Extras c p → ℂ) (z : Sample c p) :=
  if allowed h z.1 then f (proposal z.1) z.2 else 0

theorem sum_identity (h : Aligned.Ready c p) (X Y : Streams) :
    avg (selected h (ideal X Y)) = 7 * ∑ x, Distant.kept p X Y x := by
  let f (v : Pairing p) :=
    if Distant.fits v.1 then avg (ideal (c:=c) X Y v) else 0
  calc
    _ = avg (fun u : Choices p => if Multiplicity.passed h.counts.groups u
        then f (proposal u) else 0) := by
      rw [avg_pairs]
      apply congrArg avg
      funext u
      by_cases hp : Multiplicity.passed h.counts.groups u = true
      · by_cases hf : Distant.fits (proposal u).1 = true
        · simp only [selected,allowed,hp,hf,f,ite_true,Bool.true_and]
        · simp [selected,allowed,hp,hf,f,avg_constant]
      · simp [selected,allowed,hp,avg_constant]
    _ = _ := by
      rw [exact_weight h.counts f,mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hf : Distant.fits x = true
      · by_cases he : eligible (Select.slots p) x = true
        · have hx : 0 < degree x ∧ degree x ≤ Select.slots p := of_decide_eq_true he
          simpa only [Distant.kept,f,hf,he,ite_true,Grouped.rounded] using
            scaled h hx.2 hf X Y
        · simp [Distant.kept,Grouped.rounded,he,hf]
      · simp [Distant.kept,hf,f]

theorem sum_error (h : Aligned.Ready c p) (X Y : Streams) :
    ‖avg (selected h (contribution X Y)) - 7 * ∑ x, Distant.kept p X Y x‖ ≤
      (1:ℝ)/2^Quotients.limit p := by
  rw [←sum_identity h,←Crossing.avg_sub]
  apply Crossing.avg_norm _ _ (by positivity)
  intro z
  simp only [selected]
  split
  next hz =>
    obtain ⟨hu,hf⟩ := Bool.and_eq_true_iff.mp hz
    obtain ⟨hp,hx,hy⟩ := canonical h z.1 hu
    exact error h hx hp hy hf X Y z.2
  next => rw [sub_self,norm_zero];positivity

end

end Payment

end UnitaryQFT.Preprocessing.Wired
