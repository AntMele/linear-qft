import UnitaryQFT.Tiles.Check

/-! Evaluate the complete trial in superposition. All unused coin registers return to the uniform average. -/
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

open Select (slots)
variable {u : Correction.Settings}
abbrev SpaceTape (p : ℕ) := Tape (slots p) p (Dyadic.wordWidth p)

def tapeWidth (K p q : ℕ) :=
  6 + (6 + (p + (K*p + (K*q + K*drawBits p q))))

def tapePins (K p q : ℕ) : Pos (Tape K p q) ≃ Fin (tapeWidth K p q) :=
  joinOrder (wordOrder _) (joinOrder (wordOrder _)
    (joinOrder (wordOrder _) (joinOrder (Order.arr (wordOrder _) K)
      (joinOrder (Order.arr (wordOrder _) K) (Order.arr (drawPins p q) K)))))

def trialCost (u : Correction.Settings) := 2000000000000 + fullCost u
def avgCost (u : Correction.Settings) := trialCost u + 10000000

def masked (f : Wide.Ready u p) (m : ℕ) :
    Wide.Net (Crossing.trial (K:=slots p) (p:=p) (q:=Dyadic.wordWidth p) m)
      (repeats u * Correction.tol (Wide.divisor u) p) (trialCost u * 2^p) := by
  let w := Dyadic.wordWidth p
  let K := slots p
  have hp := f.width_ok.large
  have hk := (Sampling.budget (p:=p) (by omega)).limit
  let a := address (circuit f) (dataPins K p w) (sourceCode K p w)
  let v := attach (Block.test (check m hk)) a (tapePins K p w)
  refine Wide.Net.bound (Wide.Net.same v (t:=Crossing.trial m) ?_) le_rfl ?_
  · intro x
    change (if accepted m x then (1:ℂ) else 0)*factors u.machine (source x) = _
    rw [ite_mul,one_mul,zero_mul]
    exact evaluate _ _
  · obtain ⟨hl,hi,hq⟩ := dimensions hp
    have hu := (shape hp).rows
    have hx := Outer.word_bound p
    have hpos : 0 < 2^p := by positivity
    unfold gatherCost trialCost
    dsimp only [K,w]
    ring_nf at hl hi hq ⊢
    omega

@[inline] def onEmpty {B : Type} [Reg B] [Fintype B] [DecidableEq B]
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] (e : Pos B ≃ Fin b) {v : B → ℂ}
    (c : Wide.Net v δ g) : Wide.Net (fun _ : A => avg v) δ (g+49*b+9*b) :=
  mean (v:=fun x : A × B => v x.2) (Wide.Net.pull (B:=A × B) c e (fun j => Sum.inr (Sum.inr j)) (u:=@Prod.snd A B) (fun _ _ => rfl)) e

noncomputable def factor (p m : ℕ) :=
  avg (Crossing.trial (K:=slots p) (p:=p) (q:=Dyadic.wordWidth p) m)

def average (A : Type) [Reg A] [Fintype A] [DecidableEq A] (f : Wide.Ready u p) (m : ℕ) :
    Wide.Net (fun _ : A => factor p m) (repeats u * Correction.tol (Wide.divisor u) p)
      (avgCost u * 2^p) := by
  let a := onEmpty A (tapePins (slots p) p (Dyadic.wordWidth p)) (masked f m)
  refine Wide.Net.bound a le_rfl ?_
  have hp := f.width_ok.large
  obtain ⟨hl,hi,hq⟩ := dimensions hp
  have hu := (shape hp).rows
  have hx := Outer.word_bound p
  have hpos : 0 < 2^p := by positivity
  unfold avgCost tapeWidth drawBits
  ring_nf at hl hi hq ⊢
  omega

end Tiles

end UnitaryQFT.Preprocessing.Wired
