import UnitaryQFT.Quotients.Cutoff
import UnitaryQFT.Tiles.Compose

/-! All the remainder tests share one bank of slots. Copying, comparing and rejecting requests above capacity cost a linear number of gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Quotients

variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}
open Select


open Drawing Replicate

structure Ready (m p J : ℕ) : Prop where
  large : 3 ≤ p
  positive : 0 < J
  room : m ≤ J*slots (p+5)
  width : m ≤ 2^(p+5)

def count (c : Compact.Machine) (J p : ℕ) := c.size (2^Replicate.height J (p+5))
def spend (c : Compact.Machine) (J : ℕ) := c.ratio*(4*J)*32

theorem count_le (c : Compact.Machine) (hJ : 0 < J) (p : ℕ) :
    count c J p * (p+5) ≤ spend c J * 2^p := by
  apply (Nat.mul_le_mul_right _ (c.size_le (show 0 < 2^Replicate.height J (p+5) by positivity))).trans
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ (Replicate.volume hJ (p+5))).trans
  unfold spend
  rw [pow_add]
  exact le_of_eq (by ring)

def expense (c : Compact.Machine) (J : ℕ) :=
  90000000*(J*64+1)+9*Replicate.bound c J 9*32+52000000*spend c J+810

theorem room_le (h : Ready m p J) : m*(p+5) ≤ J*64*2^p := by
  exact (Nat.mul_le_mul_right _ h.room).trans (by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (slots_space _)).trans (by rw [pow_add];exact le_of_eq (by ring)))

theorem linear (c : Compact.Machine) (h : Ready m p J) :
    9 * (2000000*(m+1)*(p+5)) + 810 + (m*each p +
      (9*(Replicate.bound c J 9 * 2^(p+5)) + count c J p * each p +
       (count c J p + count c J p * ((p+5)+(5*p+1+(2*p+1)))))) ≤ expense c J * 2^p := by
  have ha := count_le c h.positive p
  have hb := room_le h
  have hc := Nat.lt_two_pow_self (n:=p)
  unfold expense each
  rw [pow_add]
  ring_nf at ha hb ⊢
  omega

noncomputable def clipped (c : Compact.Machine) (J : ℕ) (x : Ledger m (p+5) p) : ℂ :=
  if fits J x then heads x * tails (produce c (pack p) (p+5) (Replicate.height J (p+5)) x)
  else 0

def compare (c : Compact.Machine) (h : Ready m p J) :
    Block (clipped (m:=m) (p:=p) c J) (expense c J * 2^p) := by
  let v := Replicate.generate (pack p) c (D₀:=9) (by omega) h.positive h.room (by omega)
  let a := (laterList (count c J p) (p+5) p).pull (pins _ _ _) v
  exact (Routing.filter ((firstList m (p+5) p).prod a) (fitsCode h.width J)).bound (linear c h)

def repeatTests (c : Compact.Machine) (h : Ready m p J) :
    Wide.Net (terms (m:=m) (p:=p)) (1/2^limit p) (expense c J * 2^p) := by
  let v := compare c h
  refine ⟨v.circuit,⟨_,v.works,fun x => ?_⟩,v.cost⟩
  rw [clipped]
  split
  · next hx =>
    rw [test_product (Replicate.generated (pack p) c x (J:=J) (of_decide_eq_true hx)),sub_self,
      norm_zero]
    positivity
  · exact discarded h.large h.positive (by assumption)

end Quotients

end UnitaryQFT.Preprocessing.Wired
