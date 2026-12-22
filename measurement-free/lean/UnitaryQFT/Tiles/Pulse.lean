import UnitaryQFT.Tiles.Generate

/-! A single product phase on two 2q-bit registers evaluates any power of the phase in the overlap kernel. -/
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
abbrev Coin (q : ℕ) := Bool × Word q × Word q
abbrev Mark (p q : ℕ) := Bool × Point p q

def power (u : Point p q) (j : ℕ) : Shift (2*q) :=
  (((UnitaryQFT.high u.1 * 2^(q/2):ℕ) : Word (2*q)) -
   ((residue q u.2.1 (magnitude u) * 2^q:ℕ) : Word (2*q)), ↑j)

theorem power_exact (even : q/2+q/2=q) (u : Point p q) (j : ℕ) :
    pulse (power u j) = rotor u ^ j := by
  let d := residue q u.2.1 (magnitude u)
  let v : Word (2*q) := (↑(d*2^q:ℕ) : Word (2*q)) * ↑j
  have hn : χ v ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_χ];norm_num)
  apply mul_right_cancel₀ hn
  change χ ((_ - (↑(d*2^q:ℕ) : Word (2*q))) * (↑j:Word (2*q))) * χ v =
    Crossing.root u.1 d ^ j * χ v
  rw [←χ_add,sub_mul,sub_add_cancel,←Nat.cast_mul,χ_nat]
  unfold v Crossing.root
  rw [←Nat.cast_mul,χ_nat,←turn_pow,←turn_add]
  congr 1
  push_cast
  have hh : (2:ℝ)^q = 2^(q/2)*2^(q/2) := by rw [←pow_add,even]
  rw [two_mul q,pow_add,hh]
  field_simp
  ring

def low (i : ℕ) (u : Word q) := u.val%2^i

def signedPower (u : Point p q) (z : Coin q) :=
  power u (low (Crossing.bits p (level u) q) z.2.2 + 2^q*z.1.toNat)

noncomputable def signedTerm (u : Point p q) (z : Coin q) : ℂ :=
  if low (Crossing.bits p (level u) q) z.2.2 < low (Crossing.bits p (level u) q) z.2.1
    then (-1:ℂ)^z.1.toNat * pulse (signedPower u z) else 0

theorem plain (hi : i ≤ q) (w : ℂ) :
    avg (fun z : Word q => w ^ low i z) = shortMean (2^i) w := by
  rw [shortMean];push_cast
  exact low_avg hi (fun j => w^j)

theorem scale (hi : i ≤ q) (w : ℂ) (e : ℕ) :
    avg (fun z : Word q × Word q =>
      if low i z.2 < low i z.1 then (-1:ℂ)^e * w^(low i z.2 + 2^q*e) else 0) =
      (∑ b ∈ range (2^i), ∑ j ∈ range b, (-1:ℂ)^e * w^(j+2^q*e)) / (2^i:ℂ)^2 := by
  let f := fun j : ℕ => (-1:ℂ)^e*w^(j+2^q*e)
  rw [avg_pairs]
  convert low_avg hi (fun b => (∑ j ∈ range b, f j)/(2^i:ℂ)) using 1
  · apply congrArg avg; funext b
    exact upto hi (Nat.mod_lt b.val (by positivity : 0 < 2^i)).le f
  · rw [←Finset.sum_div,div_div,sq]

theorem signed_exact (even : q/2+q/2=q) (u : Point p q) :
    avg (signedTerm u) =
      signed (2^q) (2^Crossing.bits p (level u) q) (rotor u) := by
  rw [avg_pairs]
  simp only [signedTerm,signedPower,power_exact even,scale (bits_le p (level u) q)]
  rw [Inverse.signed,sum_range_succ,sum_range_one]
  rw [show ∀ f : Bool → ℂ, avg f = (f false + f true)/2 from fun f => by simp [avg,add_comm]]
  simp only [Bool.toNat_false,Bool.toNat_true,Nat.cast_pow,Nat.cast_ofNat]
  rw [←add_div,div_div,mul_comm _ (2:ℂ)]

end Tiles

end UnitaryQFT.Preprocessing.Wired
