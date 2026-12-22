import HexagonV2.Expansion.Layout

/-!
# Factoring the mean at fixed degrees

Only groups of positive degree require a length. The other lengths have
a unique extension by zero. The two independent lists of choices now
supply the Taylor factors and the reciprocal factorials.
-/

noncomputable section
namespace HexagonV2.Expansion
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT.Preprocessing.Wired
open UnitaryQFT.Preprocessing.Wired.Multiplicity UnitaryQFT.Preprocessing.Wired.Select
open HexagonV2.Factorial
open scoped Classical

variable {p g L n q j m a b k t u v H : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport UnitaryQFT.Preprocessing.Wired.Sampling
variable {x J d : Counts g p} {addr : Labels g n p} {A : Type}


/-- No additional comparisons are needed in an empty group. -/
def consistent (x J : Counts g p) : Prop :=
  ∀ i, (x i).val = 0 → (J i).val = 0

def active (x J : Counts g p) : Prop :=
  0 < degree x ∧ degree x ≤ slots p ∧ degree J < extra p ∧ consistent x J

def part (z : Fin g → ℂ) (x J : Counts g p) :=
  Grouped.weight z x * Grouped.scale p ^ degree x *
    ((∏ i, keys p (x i).val) * ∏ i, series p (x i).val (J i).val)

theorem empty_series (hj : 0 < j) : series p 0 j = 0 := by
  refine sum_eq_zero fun s _ => if_neg ?_
  exact fun h => Nat.not_lt_zero _ (h.2 ⟨0,hj⟩)

theorem empty_product (h : ¬ consistent x J) :
    (∏ i, series p (x i).val (J i).val) = 0 := by
  unfold consistent at h
  push_neg at h
  obtain ⟨i,hi,hj⟩ := h
  exact prod_eq_zero (mem_univ i) (by rw [hi]; exact empty_series (Nat.pos_of_ne_zero hj))

theorem grouped (z : Fin g → ℂ) (x : Counts g p) :
    (∑ J : Counts g p, if active x J then part z x J else 0) = contribution z x := by
  unfold contribution
  split
  · next hx =>
    obtain ⟨h₁,h₂⟩ := of_decide_eq_true hx
    unfold sample
    simp only [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    by_cases h : consistent x J
    · simp [part,active,h,h₁,h₂,values]
      split <;> ring
    · simp [active,h,values,empty_product h]
  · next hx =>
    refine sum_eq_zero fun J _ => if_neg ?_
    exact fun h => hx (decide_eq_true ⟨h.1,h.2.1⟩)

variable [Fintype A] [Reg A]

theorem cardinal (A : Type) [Reg A] [Fintype A] :
    Fintype.card A = 2^width A := by
  rw [Fintype.card_congr (Reg.enc (A:=A)),Fintype.card_fun,Fintype.card_bool]
  rfl

theorem normalized_factors (C : Coverage H x addr) (f : Fin g → A → ℂ) (z : Fin g → ℂ)
    (hz : ∀ i, ∑ a, f i a = Grouped.scale p * z i) :
    avg (factors (H:=H) x addr f) =
     (Grouped.weight z x * Grouped.scale p ^ degree x) / 2^(width A*degree x) := by
  haveI : Nonempty A := ⟨zeros A⟩
  rw [avg_factors C]
  simp only [avg,hz,cardinal A,Nat.cast_pow,Nat.cast_ofNat,div_pow,mul_pow,prod_div_distrib,
    prod_mul_distrib,prod_pow_eq_pow_sum,← pow_mul]
  rw [mul_comm _ (∏ i, z i ^ (x i).val),← mul_sum]
  rfl

abbrev Draw (n p H : ℕ) := Fin n → Draws p H

def contributionAt (x J : Counts g p) (addr : Labels g n p) (f : Fin g → A → ℂ)
    (y : Sheet n H A × Draw n p H) : ℂ :=
  if works x J addr y.2 then factors x addr f y.1 else 0


theorem contribution_avg (hH : 0 < H) (hc : Requested d addr) (hs : Sized H x J d)
    (f : Fin g → A → ℂ) (z : Fin g → ℂ) (hz : ∀ i, ∑ a, f i a = Grouped.scale p * z i) :
    avg (contributionAt (H:=H) x J addr f) =
     part z x J * 2^(3*p*degree J) / 2^(width A*degree x) := by
  obtain ⟨C⟩ := coverage (u:=x) hc hH (fun i => (le_max_left _ _).trans (sufficient hs hH i))
  have he : contributionAt (H:=H) x J addr f =
      fun y => factors x addr f y.1 * (if works x J addr y.2 then 1 else 0) := by
    funext y
    simp [contributionAt]
  rw [he,avg_product _ (fun y : Draw n p H => if works x J addr y then 1 else 0),
    normalized_factors C f z hz,avg_ok x J hH hc (sufficient hs hH)]
  unfold part degree values
  ring

end HexagonV2.Expansion
