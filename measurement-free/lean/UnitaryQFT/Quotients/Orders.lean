import UnitaryQFT.Quotients.Draw
import UnitaryQFT.Multiplicity.Factors

/-! One row per denominator is enough. We copy the row for j as many times as the verified multiplicity list requests, then draw the repetition counts. -/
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


open Multiplicity

def request (y : ListOf K p) : Ledger K p p := (fun _ => true,fun j => (y j,entry p j.val))
theorem count_exact (y : ListOf K p) : Replicate.total (request y) = degree y := by
  simp [Replicate.total,Replicate.amount,request,degree,values]

def requestCode (K p : ℕ) :
    Code (request (K:=K) (p:=p)) (6*(K+K*(p+(5*p+1+(2*p+1))))) := by
  let r : Read (ListOf K p) (Ledger K p p) := fun j =>
    match j with
    | .inl _ => .inl true
    | .inr (i,.inl a) => .inr (i,a)
    | .inr (i,.inr (.inl a)) => .inl ((row p i.val).out.1.testBit a.val)
    | .inr (i,.inr (.inr a)) => .inl ((row p i.val).out.2.testBit a.val)
  refine Code.read (r:=r) ?_ (pins K p p)
  rintro z (_|⟨j,a|a|a⟩)
  · rfl
  · rfl
  · exact bit_cast _ a.isLt
  · exact bit_cast _ a.isLt

def orders (c : Compact.Machine) (y : ListOf K p) : Ledger (Tiles.rows c p) p p :=
  Replicate.produce c (pack p) p (Replicate.height 1 p) (request y)

noncomputable def expression (c : Compact.Machine) (y : ListOf K p) := target (orders c y)
noncomputable def coefficient (p : ℕ) (j : ℕ) := approx (entry p j)

theorem expression_eq {y : ListOf K p} (h : degree y ≤ slots p) :
    expression c (K:=K) (p:=p) y =
      (∏ j, (coefficient p j.val) ^ values y j) / 2^((p+5)*degree y) := by
  have ht : Replicate.Copies (request y) (orders c y) := Replicate.generated (pack p) c (request y) (J:=1) (by rwa [count_exact,one_mul])
  rw [expression,target,Tiles.replicated (y:=orders c y) ht (fun z => approx z/2^(p+5))]
  simp only [Replicate.amount,request,ite_true,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,
    coefficient,degree,values,pow_mul]

def taps (c : Compact.Machine) := 2*c.ratio + 1

theorem rows_le (c : Compact.Machine) (p : ℕ) : Tiles.rows c p ≤ taps c * slots p := by
  apply (c.size_le (show 0 < 2^Tiles.height p by positivity)).trans
  have hh : 2^Tiles.height p ≤ 2*slots p := by
    simpa [Tiles.height,Replicate.height] using Select.power_le (slots_pos p)
  exact (Nat.mul_le_mul_left _ hh).trans (by unfold taps;ring_nf;omega)

theorem enough (c : Compact.Machine) (hp : 3 ≤ p) (ht : taps c ≤ p) :
    Ready (Tiles.rows c p) p (taps c) := by
  have hr := rows_le c p
  refine ⟨hp,by unfold taps;omega,hr.trans (Nat.mul_le_mul_left _ (Circle.slots_larger (by omega))),?_⟩
  have hs := (Nat.mul_le_mul_right (slots p) ht)
  rw [mul_comm p] at hs
  have hh := slots_space p
  rw [pow_add]
  omega

end Quotients

end UnitaryQFT.Preprocessing.Wired
