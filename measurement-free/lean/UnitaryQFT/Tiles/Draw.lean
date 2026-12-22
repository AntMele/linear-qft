import UnitaryQFT.Tiles.Pulse

/-! One sign bit and two independent uniforms suffice for both the leading term and a factor in either geometric series. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}


open Crossing Sampling Inverse
abbrev Tap (p q : ℕ) := Mark p q × Coin q

def clip (u : Point p q) : Point p q :=
  (u.1,u.2.1,if level u < q then u.2.2.1 else 0,u.2.2.2)

theorem clip_id {u : Point p q} (h : valid u) : clip u = u := by
  simp [clip,h.1]

theorem clipped (u : Point p q) (h : 0 < q) : level (clip u) < q := by
  simp only [clip,level]
  split <;> simp_all

def small (u : Point p q) := decide (level u ≤ 2*p)
def length (u : Point p q) := Crossing.bits p (level (clip u)) q
def shorter (u : Point p q) (z : Word q) := low (length u) z
def triangle (tail : Bool) (u : Point p q) := !tail && !small u

def minus (tail : Bool) (x : Tap p q) := triangle tail x.1.2 && x.2.1
def pass (tail : Bool) (x : Tap p q) :=
  !x.1.1 || (decide (valid x.1.2) && !(tail && small x.1.2) &&
    (!triangle tail x.1.2 || decide (shorter x.1.2 x.2.2.2 < shorter x.1.2 x.2.2.1)))
def signBit (tail : Bool) (x : Tap p q) := x.1.1 && minus tail x

def key (tail : Bool) (x : Tap p q) : Shift (2*q) :=
  power (clip x.1.2) (if x.1.1 then shorter x.1.2 x.2.2.2 + 2^q*(minus tail x).toNat else 0)

noncomputable section

def weight (tail : Bool) (x : Tap p q) : ℂ :=
  (if pass tail x then 1 else 0) * (if signBit tail x then -1 else 1)

def ticket (tail : Bool) (x : Tap p q) := weight tail x * pulse (key tail x)
def stem (u : Point p q) := if valid u then lead u else 0
def kernel (tail : Bool) (z : Mark p q) :=
  if z.1 then (if tail then rate z.2 else stem z.2) else 1

theorem plain_draw (even : q/2+q/2=q) (u : Point p q) (tail : Bool) (hv : valid u)
    (ht : small u = !tail) (z : Coin q) :
    ticket tail ((true,u),z) = rotor u ^ low (Crossing.bits p (level u) q) z.2.2 := by
  cases tail <;> simp [ticket,weight,signBit,pass,minus,triangle,ht,hv,key,clip_id hv,
    shorter,length,power_exact even]

theorem signed_draw (u : Point p q) (hv : valid u) (ht : small u = false) (z : Coin q) :
    ticket false ((true,u),z) = signedTerm u z := by
  simp [ticket,weight,signBit,pass,minus,triangle,ht,hv,key,clip_id hv,
    shorter,length,signedTerm,signedPower]
  cases z.1 <;> simp
  split <;> simp

theorem kernel_mean (even : q/2+q/2=q) (tail : Bool) (z : Mark p q) :
    avg (fun y => ticket tail (z,y)) = kernel tail z := by
  obtain ⟨on,u⟩ := z
  cases on
  · simp [ticket,weight,pass,signBit,key,kernel,power_exact even,avg_constant]
  by_cases hv : valid u
  · by_cases ht : level u ≤ 2*p
    · have h : small u = true := decide_eq_true ht
      cases tail
      · simp only [plain_draw even u false hv h,avg_pairs,avg_constant,
          plain (bits_le p (level u) q)]
        simp [kernel,stem,Crossing.lead,Crossing.leading,Crossing.bits,ht,hv]
      · simp [ticket,weight,pass,h,kernel,rate,hv,Crossing.ratio,ht,avg_constant]
    · have h : small u = false := decide_eq_false ht
      cases tail
      · simp only [signed_draw u hv h,signed_exact even]
        simp [kernel,stem,Crossing.lead,Crossing.leading,ht,hv]
      · simp only [plain_draw even u true hv h,avg_pairs,avg_constant,
          plain (bits_le p (level u) q)]
        simp [kernel,rate,hv,Crossing.ratio,ht]
  · simp [ticket,weight,pass,hv,kernel,rate,stem,avg_constant]

end

end Tiles

end UnitaryQFT.Preprocessing.Wired
