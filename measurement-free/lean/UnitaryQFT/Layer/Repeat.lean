import UnitaryQFT.Layer.Single

/-! The scheduler places one list at each array entry using disjoint work wires. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Layer

open Twirl
variable {A B D : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {c t : Circuit A} {U X Y : Sq A} {a b k n p r s w g : ℕ} {d e : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I]

def spreadAt (f : Fin k → I) (c : Circuit A) : Circuit (I → A) :=
  pool c.aux k (fun i => one (f i) c) (fun _ => le_rfl)

def repeatAt (k : ℕ) (c : Circuit A) : Circuit (Fin k → A) := spreadAt id c

omit [Fintype A] [DecidableEq A] in
theorem repeat_size (hc : Size c g) (k : ℕ) : Size (repeatAt k c) (k*g) :=
  pool_size _ (fun i => one_size hc i) hc.space

theorem spread_has (f : Fin k → I) (hi : Function.Injective f) (h : Has c X) :
    Has (spreadAt f c)
      (parallel fun j => if ∃ i, f i = j then X else 1) := by
  induction k with
  | zero =>
    have he (j : I) : ¬∃ i, f i = j := by rintro ⟨i,_⟩;exact Fin.elim0 i
    simp only [spreadAt,pool_zero,he,if_false,parallel_one]
    exact empty_has _
  | succ k ih =>
    let t := fun i : Fin k => f i.succ
    have hh := split_pool (f:=fun i => one (f i) c) (b:=c.aux)
      (fun _ => le_rfl) (one_has h (f 0)) (ih t (hi.comp (Fin.succ_injective _)))
    rw [parallel_mul] at hh
    convert hh using 1
    apply congrArg parallel
    funext j
    by_cases hj : j = f 0
    · subst j
      have hn : ¬∃ i, t i = f 0 := by
        rintro ⟨i,he⟩
        exact Fin.succ_ne_zero i (hi he)
      simp [hn]
    · have he : (∃ i, f i = j) ↔ ∃ i, t i = j := by
        constructor
        · rintro ⟨i,h⟩
          cases i using Fin.cases with
          | zero => exact (hj h.symm).elim
          | succ i => exact ⟨i,h⟩
        · rintro ⟨i,h⟩
          exact ⟨i.succ,h⟩
      simp only [if_neg hj,he,Matrix.mul_one]

theorem repeat_has (h : Has c X) (k : ℕ) : Has (repeatAt k c) (copies k X) := by
  simpa only [repeatAt,copies,id_eq,exists_eq,if_true] using
    spread_has (id : Fin k → Fin k) Function.injective_id h

end Layer

end UnitaryQFT.Preprocessing.Wired
