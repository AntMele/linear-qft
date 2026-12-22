import UnitaryQFT.Tiles.Circuit

/-! Read the degree only on a nonconstant term. The work bound then controls both lists of geometric factors, including the last occupied slot. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

open Crossing Sampling BitPlans.Code Routing Inverse
variable [Reg A] [Fintype A] [DecidableEq A]

open Reciprocal
def degree (x : Tape K p q) := x.2.2.1.val+1
def field (x : Tape K p q) := x.2.2.2.2.2
def source (x : Tape K p q) : Data K p q :=
  (fun i => decide (x.1 = 0) && decide (i.val < degree x),field x)

def quiet (x : Tape K p q) :=
  ∀ i : Fin K, i.val < degree x → silent (ask p q i.val) (x.2.2.2.2.1 i)
instance (x : Tape K p q) : Decidable (quiet x) := by unfold quiet;infer_instance

def bill (x : Tape K p q) := ∑ i : Fin K, if i.val < degree x then cells (field x i) else 0
def accepted (m : ℕ) (x : Tape K p q) :=
  decide (x.1 ≠ 0) || (decide (x.2.1 ≠ 0) && Slot.sorted m (x.2.2.1,x.2.2.2.1) &&
    decide (quiet x) && decide (bill x ≤ K))

theorem quiet_iff (x : Tape K p q) (h : degree x ≤ K) :
    quiet x ↔ clean p (cut h x.2.2.2.2).1 := by
  constructor
  · intro hn i
    exact hn (i.castLE h) i.isLt
  · intro hn i hi
    have hh := hn ⟨i.val,hi⟩
    exact hh

theorem bill_eq (x : Tape K p q) (h : degree x ≤ K) :
    bill x = work (cut h x.2.2.2.2).2 :=
  Slot.active_sum h (fun i => cells (field x i))

theorem covered (x : Tape K p q) (h : accepted m x = true) (v : Bool) :
    Replicate.total (orders v (source x)) ≤ K := by
  rw [accepted,Bool.or_eq_true] at h
  rcases h with h|h
  · have hh := of_decide_eq_true h
    simp [Replicate.total,Replicate.amount,orders,source,hh]
  · have hh := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h).2
    refine le_trans (Finset.sum_le_sum (s:=univ) (f:=Replicate.amount (orders v (source x)))
      (g:=fun i => if i.val < degree x then cells (field x i) else 0) ?_) hh
    intro i _
    by_cases he : i.val < degree x <;> cases v <;>
      simp [Replicate.amount,orders,source,he,cells] <;> split <;> omega

theorem active_prod (h : k ≤ K) (f : Fin K → ℂ) :
    (∏ i, if i.val < k then f i else 1) = ∏ i : Fin k, f (i.castLE h) := by
  rw [←prod_filter]
  refine prod_bij' (fun i hi => (⟨i.val,(mem_filter.mp hi).2⟩ : Fin k))
    (fun i _ => i.castLE h) ?_ ?_ ?_ ?_ ?_
  · intros;exact mem_univ _
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,i.isLt⟩
  · intros;rfl
  · intros;rfl
  · intros;rfl

theorem pass_iff (x : Tape K p q) (hx : x.1 = 0) (hy : x.2.1 ≠ 0) (hd : degree x ≤ K) :
    accepted m x = true ↔ validIndices m (front hd x.2.2.2.1) ∧
      clean p (cut hd x.2.2.2.2).1 ∧ work (cut hd x.2.2.2.2).2 ≤ K := by
  simp only [accepted,hx,hy,ne_eq,decide_not,decide_true,Bool.not_true,Bool.false_or,
    Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,
    Slot.sorted_iff (m:=m) (x.2.2.1,x.2.2.2.1) hd,quiet_iff x hd,bill_eq x hd]
  tauto

end Tiles

end UnitaryQFT.Preprocessing.Wired
