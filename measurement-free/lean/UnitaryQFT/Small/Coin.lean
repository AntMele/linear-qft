import UnitaryQFT.Small.Debit

/-! Test leading zeros in each subword. When the cutoff lies above a whole subword, that subword imposes no condition. -/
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


def initial (L rest d : ℕ) := L - (rest-d)
def portion (L j : ℕ) (x : Word s) := Lookup.high L (L*j) x

theorem portion_bit (j : ℕ) (x : Word s) (hi : a < h) :
    bit (portion h j x) a = bit x (a+h*j) := by
  rw [portion,Lookup.high,bit_cast _ hi,Nat.testBit_div_two_pow]
  rfl

theorem selected_bit (x : Word s) (hh : 0 < h) {j : ℕ} (hj : a/h = j) :
    bit (portion h j x) (a%h) = bit x a := by
  rw [portion_bit _ _ (Nat.mod_lt _ hh),←hj,Nat.mod_add_div]

theorem portion_test (x : Word s) (L j d : ℕ) :
    lowDraw (initial L (s-L*j) d) (portion L j x) ↔
      ∀ i, i < L → s-d ≤ i+L*j → bit x (i+L*j) = false := by
  rw [lowDraw,initial]
  have h : L - (L-(s-L*j-d)) = min L (s-L*j-d) := by omega
  rw [h]
  constructor
  · intro hu i hi hi'
    rw [←portion_bit j x hi]
    apply Nat.testBit_lt_two_pow
    exact hu.2.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  · intro hp
    refine ⟨by omega,Nat.lt_pow_two_of_testBit _ ?_⟩
    intro i hi
    change bit (portion L j x) i = false
    by_cases h : i < L
    · rw [portion_bit j x h];exact hp i h (by omega)
    · exact bit_high _ (by omega)

theorem all_portions (x : Word s) (hc : n*h = s) (hh : 0 < h) (d : ℕ) :
    (∀ i : Fin n, lowDraw (initial h (s-h*i.val) d) (portion h i.val x)) ↔ x.val < 2^(s-d) := by
  simp only [portion_test]
  constructor
  · intro ha
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    change bit x i = false
    by_cases h₁ : i < s
    · have h₂ : i/h < n := (Nat.div_lt_iff_lt_mul hh).mpr (hc ▸ h₁)
      have := ha ⟨_,h₂⟩ (i%h) (Nat.mod_lt _ hh)
      rw [Nat.mod_add_div] at this
      exact this hi
    · exact bit_high _ (by omega)
  · intro ha j i _ he
    exact Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) he))

def allowed (q : Query w t m) (r : Word D) (x : Word (32*h)) : Prop :=
  debit q ≤ 32*w ∧ lowDraw (initial (32*h) r.val (debit q)) x

instance (q : Query w t m) (r : Word D) (x : Word (32*h)) : Decidable (allowed (h:=h) q r x) :=
  by unfold allowed lowDraw; infer_instance

abbrev Test (w h t m : ℕ) := (Query w t m × Word (14+2*t)) × Word (32*h)

theorem allowed_cost (hw : 2^t = w) (hd : logSize w = t+1) (hm : m ≤ t)
    (hh : 1 ≤ h) (hs : h ≤ w) :
    Computes (fun v : Test w h t m => decide (allowed (h:=h) v.1.1 v.1.2 v.2))
      (2*(K₀*(12000*(t+8))+3000*(t+8))+10000*(t+8)+100000*h) := by
  have hp : Projection (fun v : Test w h t m => v.1.1) := Projection.fst.comp Projection.fst
  have hr : Projection (fun v : Test w h t m => v.1.2) := Projection.snd.comp Projection.fst
  have hu := debit_cost hw hd hm
  let c := K₀*(12000*(t+8))+3000*(t+8)
  have he : ExactWord D (fun v : Test w h t m => debit v.1.1) c :=
    ⟨fun v => hu.bound _,hu.circuit.pre hp⟩
  have hz := he.below (32*w+1)
  have ha := (ExactWord.field hr le_rfl).sub he
  have hc := (ExactWord.const (by have := width_room hw;omega : 32*h < 2^D)).sub ha
  have ht := ((hc.truncate (2*logSize h+12)).pair (Computes.proj Projection.snd)).seq
    (lowTest_cost hh)
  have hk : 32*h < 2^(2*logSize h+12) := by
    have hu := Nat.le_pow_clog (by decide : 1 < 2) (2*h)
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : logSize h+6 ≤ 2*logSize h+12)
    rw [pow_add] at hx
    change 2*h ≤ 2^logSize h at hu
    omega
  convert (hz.conjunction ht).mono (by unfold c;omega :
    _ ≤ 2*(K₀*(12000*(t+8))+3000*(t+8))+10000*(t+8)+100000*h) using 1
  funext v
  have hv : 32*h-(v.1.2.val-debit v.1.1) < 2^(2*logSize h+12) := by omega
  apply Bool.eq_iff_iff.mpr
  simp only [allowed,initial,lowTest,lowDraw,ZMod.val_natCast,Nat.mod_eq_of_lt hv,
    Nat.lt_succ_iff,decide_eq_true_eq,Bool.and_eq_true]

end Small

end UnitaryQFT.Preprocessing.Wired
