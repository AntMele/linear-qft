import UnitaryQFT.Circle.Active
import UnitaryQFT.Lottery.Distribution

/-! Averaging the k active digit requests gives the kth power of the shared dyadic value, with the normalization from the k uniform indices. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Circle

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}

open Calibration Select


open Multiplicity Sampling

noncomputable def contribution (z : WithDegree m p) : ℂ :=
  if ∀ i, i.val < z.1.val → digit (z.2 i) = true then 1 / 2^mass z else 0

noncomputable def term (h : Word p) : ℂ := if digit h then 1/2^(h.val+1) else 0

theorem as_product {v : Slot.Count p} (h : v.val ≤ m) (z : Fin m → Word p) :
    contribution (v,z) = ∏ i : Fin v.val, term (front h z i) := by
  simp only [contribution,term,Fintype.prod_ite_zero,prod_div_distrib,prod_const_one,
    ←prod_pow_eq_pow_sum,mass,weight,Slot.active_sum h]
  have hi : (∀ i, i.val < v.val → digit (z i) = true) ↔
      ∀ i : Fin v.val, digit (front h z i) = true :=
    ⟨fun f i => f _ i.isLt,fun f i hi => f ⟨i.val,hi⟩⟩
  rw [if_congr hi rfl rfl]
  rfl

theorem expectation {v : Slot.Count p} (h : v.val ≤ m) :
    avg (fun z : Fin m → Word p => contribution (v,z)) =
      (value p:ℂ)^v.val / 2^(p*v.val) := by
  let f := fun z : Fin v.val → Word p => ∏ i, term (z i)
  calc
    _ = avg (fun z => f (front h z)) := congrArg avg (funext (as_product h))
    _ = ∏ _i : Fin v.val, avg (term (p:=p)) :=
      (average_front h f).trans (Lottery.avg_prod (X:=fun _ => Word p) fun _ => term)
    _ = _ := by
      simp only [prod_const,card_univ,Fintype.card_fin,avg_words,term,weighted,div_pow,pow_mul]

def ratio (c : Compact.Machine) := 9000000*6*32+price c*32

theorem small_charge (c : Compact.Machine) (hp : 2 ≤ p) (hm : m ≤ slots p) :
    charge (p+5) m + price c*2^(p+5) ≤ ratio c*2^p := by
  have hh : (m+1)*(p+5+1) ≤ 6*32*2^p := by
    have hu := slots_space p
    have hw := Nat.mul_le_mul_right p hm
    have hm' := Nat.mul_le_mul_left m hp
    have := Nat.lt_two_pow_self (n:=p)
    rw [add_mul,mul_add,mul_add]
    omega
  unfold charge ratio
  have := Nat.mul_le_mul_left 9000000 hh
  rw [pow_add]
  ring_nf at this ⊢
  omega

end Circle

end UnitaryQFT.Preprocessing.Wired
