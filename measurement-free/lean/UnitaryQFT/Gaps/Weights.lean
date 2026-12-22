import UnitaryQFT.Gaps.Masks

/-! Every valid mask has a unique first distance. Summing over the next distance pays one word for each additional marked row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gaps

open BitPlans BitPlans.Code Compact Sampling
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


noncomputable def test (f : Marks m → ℂ) (z : Result m w) :=
  if z.1 = 0 then f z.2 else 0

noncomputable def value (c : Word w) (f : Marks m → ℂ) :=
  ∑ x, if c.val = first x then f x / 2^(w * pop x) else 0

theorem over_first (hm : m < 2^w) (f : Marks m → ℂ) :
    avg (fun c : Word w => value c f) = ∑ x, f x / 2^(w * (pop x + 1)) := by
  rw [avg_words]
  unfold value
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun x _ => ?_
  have h (c : Word w) : c.val = first x ↔ c = ↑(first x) := by
    constructor
    · intro he
      rw [←he,ZMod.natCast_zmod_val]
    · rintro rfl
      exact ZMod.val_natCast_of_lt (lt_of_le_of_lt (first_le _) hm)
  simp only [h, sum_ite_eq',mem_univ, if_true, div_div, mul_add, mul_one, pow_add]

theorem value_start (f : Marks (m+1) → ℂ) :
    value (0 : Word w) f = ∑ x, f (place true x) / 2^(w * (pop x + 1)) := by
  rw [value,masks]
  simp [add_comm 1]

theorem value_more (c : Word w) (hc : c ≠ 0) (f : Marks (m+1) → ℂ) :
    value c f = value (c - 1) (fun x => f (place false x)) := by
  rw [value,masks,value]
  have h (x : Marks m) : (c.val = first x + 1) = ((c-1).val = first x) := by
    have := predecessor c hc
    exact propext (by omega)
  simp [h,ZMod.val_eq_zero,hc]

theorem head_step (c : Word w) (f : Marks (m+1) → ℂ) :
    avg (fun z : Fin (m+1) → Word w => test f (out c z)) =
      avg (fun y : Word w => avg (fun z : Fin m → Word w =>
          test (fun x => f (place (decide (c = 0)) x)) (out (next c y) z))) := by
  rw [← avg_pairs (fun yz : Word w × (Fin m → Word w) =>
    test (fun x => f (place (decide (c = 0)) x)) (out (next c yz.1) yz.2))]
  symm
  refine avg_equiv (Fin.consEquiv (fun _ : Fin (m+1) => Word w)) _ _ ?_
  rintro ⟨y,z⟩
  have ht : Fin.tail (Fin.cons (α:=fun _ => Word w) y z) = z := by
    funext i
    simp [Fin.tail]
  change _ = test f (out c (Fin.cons (α:=fun _ => Word w) y z))
  rw [out, Fin.cons_zero, ht]
  rfl

theorem exact_first (hm : m < 2^w) (c : Word w) (f : Marks m → ℂ) :
    avg (fun z : Fin m → Word w => test f (out c z)) = value c f := by
  induction m generalizing c with
  | zero =>
    rw [show (fun z : Fin 0 → Word w => test f (out c z)) =
        fun _ => if c = 0 then f Fin.elim0 else 0 from rfl,avg_constant]
    rw [value,Fintype.sum_unique]
    simp [pop,first,ZMod.val_eq_zero]
    split
    · exact congrArg f (Subsingleton.elim _ _)
    · rfl
  | succ m ih =>
    rw [head_step]
    have h : m < 2^w := by omega
    by_cases hc : c = 0
    · subst c
      simp only [next,if_true,decide_true,ih h]
      rw [over_first h,value_start]
    · simp only [next,if_neg hc,decide_eq_false hc,ih h,avg_constant]
      exact (value_more c hc f).symm

theorem masks_avg (hm : m < 2^w) (f : Marks m → ℂ) :
    avg (fun z : Source m w => test f (run z)) =
      ∑ x, f x / 2^(w * (pop x + 1)) := by
  rw [avg_pairs]
  simp only [run,exact_first hm]
  exact over_first hm f

end Gaps

end UnitaryQFT.Preprocessing.Wired
