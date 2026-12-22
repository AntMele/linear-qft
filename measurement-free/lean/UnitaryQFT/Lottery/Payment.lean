import UnitaryQFT.Lottery.Samples

/-! Amplification uses at most three extra bits on each selected row. The expansion pays for these bits as well as the entire row selection and all the coefficient choices. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Lottery

open Compact Sampling Strips Digits
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


def skipped (u : Ticket k) : ℕ := if u.isSome then 0 else 1

def extra : Label k → ℕ
  | none => 0
  | some (.inl _) => 1
  | some (.inr u) => skipped u.1 + skipped u.2.1 + skipped u.2.2

def overhead (y : Form m k) := ∑ i, extra (y i)
def used (u : ListOf m p k) := rolls u + fee (p+1) (describe u) + overhead (describe u)
def eligible (p d : ℕ) (y : Form m k) :=
  decide (0 < Gaps.pop (chosen y)) && decide (need y ≤ d*Select.slots p)

def within (b : ℕ) (u : ListOf m p k) :=
  decide (used u ≤ total b u) && decide (total b u ≤ 3*2^p)

theorem extra_le (u : Label k) : extra u ≤ 3*(if u.isSome then 1 else 0) := by
  rcases u with _|j|u <;> simp [extra,skipped]
  split_ifs <;> omega

theorem overhead_le (y : Form m k) : overhead y ≤ 3 * Gaps.pop (chosen y) := by
  rw [overhead,Gaps.pop,mul_sum]
  exact sum_le_sum fun i _ => extra_le (y i)

theorem allowance {y : Form m k} (hp : 4 ≤ p) (hk : k ≤ p) (hy : 0 < Gaps.pop (chosen y)) :
    fee (p+1) y + overhead y ≤ 47*p * Gaps.pop (chosen y) := by
  have hw := Nat.le_mul_of_pos_right (p+1) hy
  have hc : bits k + (p+1) + (p+1) + 3 ≤ 47*p := by unfold bits;omega
  have hf := Nat.mul_le_mul_right (Gaps.pop (chosen y)) hc
  rw [add_mul,add_mul,add_mul] at hf
  rw [fee,mul_add,mul_one]
  have := overhead_le y
  omega

theorem pop_eq (u : ListOf m p k) : Gaps.pop (chosen (describe u)) = picked u := by
  have h (x : Row p k) : (shape x).isSome = x.isSome := by rcases x with _|j|u <;> rfl
  simp only [picked,Gaps.pop,chosen,describe,h]

def ordinary (m p k : ℕ) : ListOf m p k := fun _ => none

theorem pop_zero (u : ListOf m p k) : picked u = 0 ↔ u = ordinary m p k := by
  simp only [picked,sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _), mem_univ,
    true_implies, ordinary,funext_iff]
  apply forall_congr'
  intro i
  cases u i <;> simp

variable (q : Ready p k h b d) {u : ListOf m p k} {f : Fin m → ℕ}

include q in
theorem sufficient (hb : 2 ≤ b) (hu : u ≠ ordinary m p k)
    (hn : amplitude h b d f u ≠ 0) : used u ≤ total b u := by
  have hp := Nat.pos_of_ne_zero (mt (pop_zero _).mp hu)
  have hy : 0 < Gaps.pop (chosen (describe u)) := by rwa [pop_eq]
  have ht := allowance q.large q.grid hy
  rw [pop_eq] at ht
  have hr := header_budget q hb hn
  unfold used;omega

include q in
theorem included (hb : 2 ≤ b) (hu : u ≠ ordinary m p k)
    (hn : amplitude h b d f u ≠ 0) (ht : total b u ≤ 3*2^p) :
    eligible p d (describe u) = true ∧ within b u = true := by
  have he : need (describe u) = points u := by
    obtain ⟨⟨y,z⟩,rfl⟩ := restore_surjective u
    rw [describe_restore,needed]
  have hp := Nat.pos_of_ne_zero (mt (pop_zero _).mp hu)
  simp [eligible,within,pop_eq,hp,he,slots_of_cutoff q ht,sufficient q hb hu hn,ht]

end Lottery

end UnitaryQFT.Preprocessing.Wired
