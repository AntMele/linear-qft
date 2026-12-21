import UnitaryQFT.Compact.Progress

/-! A sender uses its first free port. Later rounds cannot use the same receiver, since the current sender is already its only active neighbor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


def paths (a : Ports m n d) : ℕ → Marks m → Edges m d
  | 0, _ => fun _ => false
  | k+1, x => fun e => first a x e.1 e.2 || paths a k (rest a x) e

variable {u v : Fin m × Fin d}

theorem source (hu : paths a k x u = true) : x u.1 = true := by
  induction k generalizing x with
  | zero => simp [paths] at hu
  | succ k ih =>
    rw [paths,Bool.or_eq_true] at hu
    exact hu.elim (fun h => ((chosen ..).mp h).1)
      (fun h => ((remainder ..).mp (ih h)).1)

theorem later (hu : first a x u.1 u.2 = true)
    (hv : paths a k (rest a x) v = true) : u.1 ≠ v.1 := by
  have hh := ((remainder ..).mp (source hv)).2
  have hf := ((chosen ..).mp hu).2.1
  intro he
  rw [he,hh] at hf
  contradiction

theorem sender (hu : paths a k x u = true) (hv : paths a k x v = true)
    (he : u.1 = v.1) : u = v := by
  induction k generalizing x with
  | zero => simp [paths] at hu
  | succ k ih =>
    rw [paths,Bool.or_eq_true] at hu hv
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · rw [he] at hu
      exact Prod.ext he (one_choice _ _ _ hu hv)
    · exact (later (u:=u) hu hv he).elim
    · exact (later (u:=v) hv hu he.symm).elim
    · exact ih hu hv

theorem receiver (hu : paths a k x u = true) (hv : paths a k x v = true)
    (he : a u.1 u.2 = a v.1 v.2) : u = v := by
  induction k generalizing x with
  | zero => simp [paths] at hu
  | succ k ih =>
    apply sender hu hv
    have hx := source hu
    have hy := source hv
    rw [paths,Bool.or_eq_true] at hu hv
    rcases hu with hu|hu
    · exact unique_source hu hy he
    rcases hv with hv|hv
    · exact (unique_source hv hx he.symm).symm
    · exact congrArg Prod.fst (ih hu hv)

theorem routed (hd : 0 < d) (hr : (graph a).Regular d) (he : (graph a).Expands d R)
    (hx : ((support x).card:ℝ) ≤ R) (hk : (support x).card < 2^k)
    {i : Fin m} (hi : x i = true) : ∃ l, paths a k x (i,l) = true := by
  induction k generalizing x with
  | zero =>
    have := card_pos.mpr (show (support x).Nonempty from ⟨i,(active ..).mpr hi⟩)
    simp only [pow_zero] at hk
    omega
  | succ k ih =>
    by_cases h : rest a x i = true
    · have h₁ := reduction hd hr he hx
      have h₂ : ((support (rest a x)).card:ℝ) ≤ R :=
        le_trans (by exact_mod_cast card_le_card (shrinks a x)) hx
      rw [pow_succ] at hk
      obtain ⟨l,hl⟩ := ih h₂ (by omega) h
      exact ⟨l,by simp [paths,hl]⟩
    · obtain ⟨l,hl⟩ := has_choice a x i hi (by simpa using h)
      exact ⟨l,by simp [paths,hl]⟩

end Compact

end UnitaryQFT.Preprocessing.Wired
