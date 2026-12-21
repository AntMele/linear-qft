import UnitaryQFT.Small.Screens
import UnitaryQFT.Small.Coin

/-! The only constants shared by the trials are their endpoints and the digits of π/4. Both are loaded bit by bit. -/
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


abbrev Source (w t m : ℕ) := Shift w × Draw w t m
abbrev Table (w : ℕ) := Fin (128*w) → Bool

def ask (v : Source w t m) : Query w t m := (v.2.2.1,v.2.2.2.1)

noncomputable def points (d w h j : ℕ) : Bounds d :=
  ((↑(h*j),↑(h*(j+1))),(↑(128*h*j),↑(128*h*(j+1))),↑(lowCount w h j),↑(32*w-32*h*j))

noncomputable def limits (w h t j : ℕ) := points (14+2*t) w h j

noncomputable def piWord (w : ℕ) : Word (128*w) :=
  (bitsEquiv _).symm (fun i => digitBit (π/4) i.val)

noncomputable def inputs (h j : ℕ) (u : Word (128*w)) (v : Source w t m) : Slice w h t m :=
  ((ask v,limits w h t j),(portion h j v.1.1,portion h j v.1.2),
    portion (128*h) j u,portion (32*h) j v.2.2.2.2)

def trialWidth (w h t m : ℕ) :=
  (m+(2^m*(t+t)+(2^m*(logSize w+6)+2^m*(logSize w+6)))+
    ((14+2*t+(14+2*t))+((14+2*t+(14+2*t))+(14+2*t+(14+2*t)))))+
    ((h+h)+(128*h+32*h))

def arrange (w h t m : ℕ) : Pos (Slice w h t m) ≃ Fin (trialWidth w h t m) :=
  let u := bothOrder (14+2*t)
  joinOrder (joinOrder (joinOrder (wordOrder m) (dataOrder w t (2^m)))
    (joinOrder u (joinOrder u u)))
    (joinOrder (bothOrder h) (joinOrder (wordOrder (128*h)) (wordOrder (32*h))))


end Small

end UnitaryQFT.Preprocessing.Wired
