import HexagonV2.Arithmetic.CompareWord
import HexagonV2.Arithmetic.Test
import HexagonV2.Scan.Indices
import HexagonV2.Physical.Masks

/-!
# Parallel comparisons of adjacent words

Copy all left endpoints in one layer and all right endpoints in a second.
The independent checks then use disjoint registers. A single threshold
test combines their outcomes.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Scan
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
  {c q b d s t u w h H : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- Run one test per row and require that all of them pass. -/
theorem all_cost (hc : Tester c) (I : Type) [Fintype I] [DecidableEq I]
    {f : A → Bool} (hf : Computes f b d) :
    Computes (fun x : I → A => decide (∀ i, f (x i) = true))
      (Fintype.card I*(b+18) + c*(Fintype.card I+1))
      (d+18 + c*(Nat.clog 2 (Fintype.card I)+1)) := by
  apply (((hf.seq negate).rows I).seq (hc I 0)).change
  intro x
  have he : HexagonV2.Checks.count (fun i => !f (x i)) ≤ 0 ↔ ∀ i, f (x i) = true := by
    simp [HexagonV2.Checks.count, filter_eq_empty_iff]
  simp only [he]

/-- Every consecutive pair occurs exactly once. -/
def neighbors (x : Fin (n+1) → A) (i : Fin n) : A × A := (x i.castSucc, x i.succ)

theorem neighbors_cost (A : Type) [Reg A] [Fintype A] [DecidableEq A] (n : ℕ) :
    Computes (neighbors (A:=A) (n:=n)) (20*(n*width A)) 18 := by
  have l := take_cost A (Fin.castSucc_injective n)
  have r := take_cost A (Fin.succ_injective n)
  exact ((l.fork r).output (split_layout _ A A).symm).mono
    (by rw [Fintype.card_fin]; omega) (by omega)

def adjacent (f : A × A → Bool) (x : Fin n → A) : Prop :=
  ∀ i l, i.val + 1 = l.val → f (x i,x l) = true

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem adjacent_iff {f : A × A → Bool} {x : Fin (n+1) → A} :
    adjacent f x ↔ ∀ i : Fin n, f (neighbors x i) = true := by
  constructor
  · intro h i
    exact h i.castSucc i.succ rfl
  · intro h i l hil
    let r : Fin n := ⟨i.val, by omega⟩
    rw [show i = r.castSucc from Fin.ext rfl, show l = r.succ from Fin.ext hil.symm]
    exact h r

theorem adjacent_cost (hc : Tester c) {f : A × A → Bool} (hf : Computes f b d) (n : ℕ) :
    Computes (fun x : Fin n → A => decide (adjacent f x))
      (n*(20*width A+b+18) + (c+9)*(n+1)) (d+36 + (c+9)*(Nat.clog 2 n+1)) := by
  cases n with
  | zero =>
    apply ((Computes.const (Fin 0 → A) true).mono (by simp) (by simp; omega)).change
    intro x
    simp [adjacent]
  | succ n =>
    have h := (neighbors_cost A n).seq (all_cost hc (Fin n) hf)
    apply (h.mono ?_ ?_).change
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, adjacent_iff]
    · rw [Fintype.card_fin]
      ring_nf
      omega
    · rw [Fintype.card_fin]
      have he := Nat.mul_le_mul_left c (Nat.clog_mono_right 2 (Nat.le_succ n))
      rw [Nat.succ_eq_add_one] at he
      ring_nf at he ⊢
      omega

/-- A fixed Boolean function of the less-than and equality bits. -/
theorem comparison_layer :
    ∃ c : ℕ, ∀ (s : ℕ) (f : Verdict → Bool),
      Computes (fun z : Word s × Word s => f (verdict z))
        (c*(s+1)) (c*(Nat.clog 2 s+1)) := by
  obtain ⟨b,hb⟩ := comparison_cost
  obtain ⟨d,hd⟩ := Local.uniform Verdict Bool
  exact ⟨b+d, fun s f => ((hb s).seq (hd f)).mono (by ring_nf; omega) (by ring_nf; omega)⟩

end HexagonV2.Factorial
