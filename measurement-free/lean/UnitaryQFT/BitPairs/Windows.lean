import UnitaryQFT.BitPairs.Scale

/-! Split the residual into short windows and the terms with large exponents. The final window can extend beyond the input because those bits are zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


def member (q F : ℕ) (short : Bool) (i z : ℕ) :=
  skipped q i z && (decide (exponent i z ≤ F) == short)

noncomputable def piece (q F : ℕ) (short : Bool) (a b : ℕ → Bool) (i z : ℕ) :=
  if member q F short i z then pair (exponent i z) (a z) (b i) else 0

noncomputable def block (q F : ℕ) (short : Bool) (s t : ℕ) (a b : ℕ → Bool) :=
  ∑ i ∈ range s, ∑ z ∈ range t, piece q F short a b i z

theorem member_shift (hq : 0 < q) (h : q ∣ a) (F : ℕ) (short : Bool) (i z : ℕ) :
    member q F short (a+i) (a+z) = member q F short i z := by
  obtain ⟨k,rfl⟩ := h
  have he : exponent (q*k+i) (q*k+z) = exponent i z := by unfold exponent;omega
  have hh : (q*k+i)/q = k+i/q := by
    rw [add_comm,Nat.add_mul_div_left _ _ hq,add_comm]
  unfold member skipped
  rw [he,hh,mul_add]
  simp only [add_assoc,add_le_add_iff_left]

theorem split (x y : Word P) (q F : ℕ) :
    (∑ i ∈ range P, ∑ z ∈ range P, raw q x y i z) =
      block q F true P P (reverseBit x) (bit y) + block q F false P P (reverseBit x) (bit y) := by
  rw [block,block,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  unfold raw piece member
  cases skipped q i z <;> cases decide (exponent i z ≤ F) <;> simp

theorem outside (hq : 0 < q) (hf : F ≤ G) (hi : i < G) (x y : Word P)
    (h : ¬(a ≤ j ∧ j < a+2*G)) :
    piece q F true (reverseBit x) (bit y) (a+i) j = 0 := by
  unfold piece
  split
  · next hv =>
    have hh := (Bool.and_eq_true _ _).mp hv
    have := (gap hq hh.1).1
    have hw : exponent (a+i) j ≤ F := by simpa using hh.2
    unfold exponent at hw
    omega
  · rfl

theorem trim_window {f : ℕ → ℂ} (zero : ∀ j, P ≤ j → f j = 0)
    (small : ∀ j, ¬(a ≤ j ∧ j < a+n) → f j = 0) :
    ∑ j ∈ range P, f j = ∑ j ∈ range n, f (a+j) := by
  rw [←sum_filter_of_ne (p:=fun j => a ≤ j ∧ j < a+n) (by
    intro j _ hj;exact Classical.byContradiction fun h => hj (small j h))]
  symm
  rw [←sum_filter_of_ne (p:=fun j => a+j < P) (by
    intro j _ hj;exact Nat.lt_of_not_ge fun h => hj (zero _ h))]
  apply sum_bij' (fun j _ => a+j) (fun j _ => j-a)
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  · intro j hj
    simp only [mem_filter,mem_range] at hj ⊢
    omega
  · intro j _;omega
  · intro j hj
    simp only [mem_filter] at hj
    omega
  · intros;rfl

theorem row (hq : 0 < q) (ha : q ∣ a) (hf : F ≤ G) (hi : i < G) (x y : Word P) :
    (∑ j ∈ range P, piece q F true (reverseBit x) (bit y) (a+i) j) =
    ∑ j ∈ range (2*G), piece q F true (fun j => reverseBit x (a+j)) (fun k => bit y (a+k)) i j := by
  rw [trim_window (a:=a) (n:=2*G) (zero:=fun j hj => by
    simp [piece,reverseBit,not_lt.mpr hj,pair]) (small:=fun _ => outside hq hf hi x y)]
  refine sum_congr rfl fun j _ => ?_
  simp only [piece,member_shift hq ha,exponent,Nat.add_assoc,Nat.add_sub_add_left]

end BitPairs

end UnitaryQFT.Preprocessing.Wired
