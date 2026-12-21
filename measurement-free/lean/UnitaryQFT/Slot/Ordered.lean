import UnitaryQFT.Slot.Sum

/-! Use one comparison per adjacent pair in the active prefix. The first entry is compared with itself. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Slot

open BitPlans BitPlans.Code Order Compact Sampling Reciprocal Digits
variable {m n d b k i w q p s v u r a K P : ℕ} {t : Digits.Data}


abbrev Pick (K p : ℕ) := Word p × Choices K p

def previous (i : Fin K) : Fin K := ⟨i.val-1,by have := i.isLt; omega⟩

def good (m : ℕ) (i : Fin K) (z : Pick K p) :=
  decide (z.1.val < i.val) ||
    (decide ((z.2 i).val < m) && !decide ((z.2 i).val < (z.2 (previous i)).val))

def sorted (m : ℕ) (z : Pick K p) :=
  decide (z.1.val < K) && decide (∀ i, good m i z = true)

theorem sorted_iff (z : Pick K p) (h : z.1.val+1 ≤ K) :
    sorted m z = true ↔ validIndices m (front h z.2) := by
  have hh : z.1.val < K := h
  simp only [sorted,good,hh,decide_true,Bool.true_and,decide_eq_true_eq,Bool.or_eq_true,
    Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
  constructor
  · intro hs
    constructor
    · intro i
      exact ((hs (i.castLE h)).resolve_left (by simp;omega)).1
    · apply Fin.monotone_iff_le_succ.mpr
      intro i
      have j : ¬z.1.val < (i.succ.castLE h).val := by simp; omega
      have eq : previous (i.succ.castLE h) = i.castSucc.castLE h := by
        ext; simp [previous]
      have hv := ((hs (i.succ.castLE h)).resolve_left j).2
      rw [eq] at hv
      exact hv
  · rintro ⟨hl,hm⟩ i
    by_cases hi : z.1.val < i.val
    · exact Or.inl hi
    let j : Fin (z.1.val+1) := ⟨i.val,by omega⟩
    let l : Fin (z.1.val+1) := ⟨i.val-1,by omega⟩
    exact Or.inr ⟨hl j, hm (show l ≤ j from Nat.sub_le _ _)⟩

def first (p K : ℕ) : Code (fun z : Pick K p => z.1) (6*p) :=
  Code.read (r:=fun j => .inr (.inl j)) (fun _ _ => rfl) (wordOrder p)

def get (p : ℕ) (i : Fin K) : Code (fun z : Pick K p => z.2 i) (6*p) :=
  Code.read (r:=fun j => .inr (.inr (i,j))) (fun _ _ => rfl) (wordOrder p)

def goodCode (m p : ℕ) (i : Fin K) :
    Code (good (K:=K) (p:=p) m i) (70000*(p+1)) := by
  let x := (first p K).thenDo (wordOrder p) (ltConst p i.val)
  let y := (get p i).thenDo (wordOrder p) (ltConst p m)
  let w := earlier (get p i) (get p (previous i))
  exact (x.disj (y.meet w.inv)).weaken (by omega)

def sortedCost (K p : ℕ) := 700000*(K+1)*(p+1)

def sortedCode (m K p : ℕ) :
    Code (sorted (p:=p) (K:=K) m) (sortedCost K p) := by
  let f := (first p K).thenDo (wordOrder p) (ltConst p K)
  let g := every (Index.fin K) (v:=good (p:=p) m) (goodCode m p)
  refine ((f.meet g).same ?_).weaken ?_
  · intro z
    unfold sorted
    exact congrArg (decide (z.1.val < K) && ·) (decide_eq_decide.mpr Iff.rfl)
  · simp only [Index.fin,sortedCost]
    ring_nf
    omega

end Slot

end UnitaryQFT.Preprocessing.Wired
