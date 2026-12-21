import UnitaryQFT.Inner.Blocks
import UnitaryQFT.Inner.Balance

/-! A circuit for a batch of short products. It takes one smaller product list and a threshold as input. We use the same list in the forward and inverse calls. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Encoder Arguments

variable {I : Type} [Fintype I] [DecidableEq I] {i : Index I} {r : Reader}
  {α η : ℝ} {a s k n b : ℕ}

open Calibration Payloads


namespace Setup

variable {z : Setup} {C j : ℕ} {X : Bootstrap.ProductList}

def precision (z : Setup) (n s : ℕ) := s*(limit z.group n+1)

def short (z : Setup) (i : Index I) (h : z.Room i.count s) (j : ℕ)
    (X : Bootstrap.ProductList) (k : ℕ) :=
  correct (pairOrder i s) (z.cells i h j X) (z.precision i.count s) k

theorem precision_bounds (z : Setup) (n s : ℕ) :
    n*s ≤ z.group^2 * z.precision n s ∧ z.precision n s ≤ (n+1)*s := by
  have hp := pow_pos (show 0 < z.group from z.positive) 2
  unfold precision limit
  constructor
  · have hh := Nat.lt_mul_div_succ n hp
    rw [mul_comm s,←mul_assoc]
    exact Nat.mul_le_mul_right _ hh.le
  · rw [mul_comm s]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.div_le_self _ _) _)

def shortFactor (z : Setup) (C j : ℕ) := 500000*(z.charge C j+5)

theorem short_size (h : z.Fits i.count s) (hx : Inner.Sized X s C) (j k : ℕ) :
    Size (z.short i h.toRoom j X k) (z.shortFactor C j*i.count*(s+1)) := by
  have hw := (z.precision_bounds i.count s).2
  rw [add_mul,one_mul] at hw
  have hn := h.nonempty
  have hs : s ≤ i.count*s := Nat.le_mul_of_pos_left _ hn
  apply (correct_size (pairOrder i s) (cells_size h hx j) _ _).mono
  unfold shortFactor
  rw [mul_assoc 500000,mul_assoc 500000,add_mul,add_mul,mul_assoc 5,mul_add i.count,mul_one]
  omega

theorem near_unit {δ : ℂ} (hl : ‖δ‖ ≤ 1) (hh : ‖1-δ‖ ≤ 1/64) :
    18/25 ≤ ‖(3/4:ℂ)*δ‖ ∧ ‖(3/4:ℂ)*δ‖ ≤ 1 := by
  have he := norm_sub_norm_le (1:ℂ) δ
  rw [norm_one] at he
  rw [norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_ofNat]
  constructor <;> linarith

theorem short_has (h : z.Fits i.count s) (hx : X.Fits s C)
    (hj : Good C j) (hd : ∃ t, s = 2^t) :
    ∃ k < 2^(z.precision i.count s),
      Approx (z.short i h.toRoom j X k) ideal (60/2^(z.precision i.count s)) := by
  obtain ⟨δ,U,h₁,h₂,hu,he⟩ := cells_has h hx hj hd
  have hc : Approx (z.cells i h.toRoom j X) (fun x => ((3/4:ℂ)*δ)*ideal x)
      (1/2^(z.precision i.count s)) := by
    exact ⟨U,hu,he⟩
  have hf : ideal (zeros (Input I s)) = 1 := by
    simp [Input,ideal,dotProduct]
  obtain ⟨hl,hh⟩ := near_unit h₁ h₂
  obtain ⟨k,hk,hk'⟩ := correct_has hc (pairOrder i s) hf (fun _ => norm_χ _) hl hh
    (z.precision i.count s)
  exact ⟨k,hk,hk'.weaken (by ring_nf;exact le_rfl)⟩

end Setup

end Inner

end UnitaryQFT.Preprocessing.Wired
