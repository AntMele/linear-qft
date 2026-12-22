import UnitaryQFT.Small.Flags

/-! One short gate list is reused across all subwords. Every trial is executable, including those with an incorrect table or list. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


variable {C : ℕ}

abbrev Script (w h t m C : ℕ) := Guess (trialWidth w h t m) 1 (unitCost C*h)

def cost (w h t m C : ℕ) := 7*trialWidth w h t m+10*(1+unitCost C*h)
def limit (h C : ℕ) := 9*(1+unitCost C*h)

def segment (T : Table w) (g : Script w h t m C) (i : ℕ) : Plan (Source w t m) Bool :=
  let e := arrange w h t m
  (Plan.fromRead e (load T h t m i)).chain e
    (useGuess e boolOrder (unitCost C*h) (g.take (limit h C)))

theorem segment_size (T : Table w) (g : Script w h t m C) (i : ℕ) :
    (segment T g i).Cost (cost w h t m C) := by
  have hl : (g.take (limit h C)).length ≤ 9*(1+unitCost C*h) := List.length_take_le _ _
  exact ((Plan.read_cost (arrange w h t m) (load T h t m i)).chain
    (guess_cost (arrange w h t m) boolOrder hl) (arrange w h t m)).mono
    (by unfold cost;omega)

def sampler (n : ℕ) (hm : 2 ≤ m) (T : Table w) (g : Script w h t m C) :
    Program (Shift w) w t m :=
  control hm (Trials.accept (fun i : Fin n => segment T g i.val)
    (cost w h t m C) (fun _ => segment_size _ _ _))

theorem trial_width (q : Split w h n t m) (hy : K₀*(t+8)^3 ≤ h) :
    trialWidth w h t m ≤ 200*h := by
  have hd := q.used.2.2
  have hm := q.used.2.1
  have hh : K₀ * (t+8) ≤ h :=
    (Nat.mul_le_mul_left K₀ (Nat.le_self_pow (by decide : 3 ≠ 0) (t+8))).trans hy
  have := q.long
  unfold trialWidth
  rw [hd]
  ring_nf at hh ⊢
  omega

def rate (C : ℕ) := 90000+90*unitCost C

theorem sampler_size (q : Split w h n t m) (hy : K₀*(t+8)^3 ≤ h)
    (hm : 2 ≤ m) (T : Table w) (g : Script w h t m C) :
    (sampler n hm T g).Cost (rate C*w) := by
  apply (control_cost hm (Trials.accept_cost (p:=fun i : Fin n => segment T g i.val)
    (fun _ => segment_size _ _ _))).mono
  have hp := q.positive
  have ht := Nat.mul_le_mul_left n (trial_width q hy)
  have he : n ≤ w := (Nat.le_mul_of_pos_right _ hp.1).trans_eq q.total
  have hz : 242 ≤ 242*w := Nat.le_mul_of_pos_right _ hp.2.1
  rw [←q.total] at he hz ht ⊢
  unfold rate cost
  ring_nf at ht he hz ⊢
  omega

theorem sampler_exists (u : Room h m C) (q : Split w h n t m)
    (hy : K₀*(t+8)^3 ≤ h) (hm : 2 ≤ m) :
    ∃ (T : Table w) (g : Script w h t m C), g.length ≤ limit h C ∧
      (sampler n hm T g).Computes (Series.label (tailParts w h t)) := by
  obtain ⟨gs,hg,hc⟩ := guess_exists (arrange w h t m) boolOrder (runSlice_cost u q hy)
  let T : Table w := bitsEquiv _ (piWord w)
  refine ⟨T,gs,hg,control_has hm q (Trials.accept_has
    (f:=fun i v => runSlice (inputs h i.val (piWord w) v)) _ ?_)⟩
  intro i
  change (segment T gs i.val).Computes _
  dsimp only [segment,limit]
  rw [List.take_of_length_le hg]
  exact (Plan.read_has (load_read h t m i.val (piWord w)) (arrange w h t m)).chain hc _

end Small

end UnitaryQFT.Preprocessing.Wired
