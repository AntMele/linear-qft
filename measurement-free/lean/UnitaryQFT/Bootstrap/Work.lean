import UnitaryQFT.Bootstrap.Count

/-! A full scan budget even if the accepting list comes first. The factor two pays for finding the scratch width and then retrieving the actual list at that width. -/
namespace UnitaryQFT.Preprocessing.Bootstrap
open LinearQFT LinearQFT.Circuit Listing Calibration Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Search
variable {s C w : ℕ}

theorem total_le {A : Type} (xs : List A) (f : A → ℕ) {b : ℕ}
    (h : ∀ a ∈ xs, f a ≤ b) : (xs.map f).sum ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))
      (h x List.mem_cons_self)

def scan (C s w : ℕ) :=
  let b := widthBound C s
  ((enumerate (s+w) (C*s)).map fun gs =>
    (probe s w gs).cost + 65536*b^6).sum

def searchCost (C s : ℕ) := 2*((List.range (C*s+1)).map (scan C s)).sum

theorem scan_le (hs : 1 ≤ s) (hw : w ≤ C*s) :
    scan C s w ≤ 2^((2*widthBound C s)*(C*s) + 33*widthBound C s) := by
  let B := widthBound C s
  have hb : B = C*s+300*s := by unfold B widthBound;ring
  have ht := rows_le (by omega : s+w+1 ≤ B) (C*s)
  have hh : 65536*B^6 ≤ 2^(32*B) := by
    apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=B)).le 6)).trans
    rw [show (65536:ℕ) = 2^16 by decide, ←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add]
  refine (total_le _ _ ?_).trans (Nat.mul_le_mul_right _ ht)
  intro gs hg
  apply (Nat.add_le_add (single gs hs hw ((mem_enumerate _).mp hg)) hh).trans
  change 2^(32*B)+2^(32*B) ≤ 2^(33*B)
  rw [←mul_two,←pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem search_le (C : ℕ) (hs : 1 ≤ s) :
    searchCost C s ≤ 2^(37*(C+300)^2 * s^2) := by
  let B := widthBound C s
  have hb : B = C*s+300*s := by unfold B widthBound;ring
  have hh := total_le (List.range (C*s+1)) (scan C s)
    (fun w h => scan_le hs (by have := List.mem_range.mp h; omega))
  rw [List.length_range] at hh
  have h₀ : C*s+1 ≤ 2^B := (show C*s+1 ≤ B by omega).trans Nat.lt_two_pow_self.le
  have h₁ := Nat.mul_le_mul_left 2 (hh.trans (Nat.mul_le_mul_right _ h₀))
  apply h₁.trans
  rw [←pow_add,←pow_succ']
  apply Nat.pow_le_pow_right (by decide)
  change B+(2*B*(C*s) + 33*B)+1 ≤ _
  rw [show 37*(C+300)^2*s^2 = 37*B^2 by unfold B widthBound; ring]
  nlinarith [show 1 ≤ B by omega,show C*s ≤ B by omega]

end UnitaryQFT.Preprocessing.Bootstrap
