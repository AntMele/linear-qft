import UnitaryQFT.Tiles.Factors

/-! The two series share the same replication algorithm. Their total number of occupied slots is limited by the work test. -/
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
abbrev Space (p : ℕ) := Data (slots p) p (Dyadic.wordWidth p)

theorem volume (hp : 16 ≤ p) : slots p*Dyadic.wordWidth p ≤ 2048*2^p := by
  simpa using packedSlots (m:=slots p) (d:=1) hp (by simp)

theorem dimensions (hp : 16 ≤ p) :
    slots p ≤ 2048*2^p ∧ slots p*p ≤ 2048*2^p ∧ slots p*Dyadic.wordWidth p ≤ 2048*2^p := by
  have hw := Outer.word_bound p
  have he := volume hp
  exact ⟨le_trans (Nat.le_mul_of_pos_right _ (by omega)) he,
    le_trans (Nat.mul_le_mul_left _ (by omega)) he,he⟩

def leftCost (u : Correction.Settings) := headCost u 2048 + 1000000
def rightCost (u : Correction.Settings) :=
  9*emitCost u.machine + cost u (chunks u.machine) + 10*chunks u.machine + 1000000
def fullCost (u : Correction.Settings) := leftCost u + 8*rightCost u
def repeats (u : Correction.Settings) := 2*2048 + 2*chunks u.machine

def leftSide (f : Wide.Ready u p) :
    Wide.Net (fun x : Space p => masses (marked x))
      (2*(2048*Correction.tol (Wide.divisor u) p)) (leftCost u * 2^p) := by
  let c := heads f (volume f.width_ok.large)
  refine Wide.Net.bound (address c (markPins _ _ _) (markedCode _ _ _)) le_rfl ?_
  obtain ⟨hm,hp,hq⟩ := dimensions f.width_ok.large
  unfold leftCost
  ring_nf at hm hp hq ⊢
  omega

def rightSide (f : Wide.Ready u p) (v : Bool) :
    Wide.Net (fun x : Space p => tails u.machine (orders v x))
      (chunks u.machine * Correction.tol (Wide.divisor u) p) (rightCost u * 2^p) := by
  let c := u.machine
  let w := Dyadic.wordWidth p
  have hp := f.width_ok.large
  have hr := rows_bound c hp
  let t := panel f hr true
  let s := Replicate.pinOrder (pointCodec p w) (slots p) p
  let a := (ordersCode v (slots p) p w).thenDo s (emit c hp)
  let y := address t (markPins (rows c p) p w) a
  refine Wide.Net.bound y le_rfl ?_
  obtain ⟨hm,hi,hq⟩ := dimensions hp
  have he := Nat.mul_le_mul_left (rows c p) (Outer.word_bound p)
  unfold rightCost
  dsimp only [c,w] at hr he ⊢
  ring_nf at hm hi hq hr he ⊢
  omega

def circuit (f : Wide.Ready u p) :
    Wide.Net (fun x : Space p => factors u.machine x)
      (repeats u * Correction.tol (Wide.divisor u) p) (fullCost u * 2^p) := by
  let e := dataPins (slots p) p (Dyadic.wordWidth p)
  let a := rightSide f false
  let b := star (rightSide f true)
  let v := times a b e (fun x => tails_norm (shape f.width_ok.large) _ _)
  let y := times (leftSide f) v e (fun x => masses_norm _)
  refine Wide.Net.bound y ?_ ?_
  · unfold repeats
    push_cast
    exact le_of_eq (by ring)
  · unfold fullCost
    exact le_of_eq (by ring)

end Tiles

end UnitaryQFT.Preprocessing.Wired
