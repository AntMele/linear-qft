import UnitaryQFT.BitPlans.Panel
import UnitaryQFT.Encoding.Selector

/-! Number all four fields consecutively. A padding bit is recognized from its address in constant many word operations. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse

def layoutOf (i : Index I) (hn : i.count ≤ n*k) : I ↪ Fin n × Fin k :=
  (i.name.symm.toEmbedding.trans (Fin.castLEEmb hn)).trans finProdFinEquiv.symm.toEmbedding

omit [DecidableEq I] in
theorem in_layout (i : Index I) (hn : i.count ≤ n*k) (j : Fin n × Fin k) :
    j ∈ univ.map (layoutOf i hn) ↔ (finProdFinEquiv j).val < i.count := by
  rw [mem_map]
  constructor
  · rintro ⟨x,_,rfl⟩
    change (finProdFinEquiv (finProdFinEquiv.symm _)).val < _
    rw [Equiv.apply_symm_apply]
    exact (i.name.symm x).isLt
  · intro h
    let u : Fin i.count := ⟨(finProdFinEquiv j).val,h⟩
    refine ⟨i.name u,mem_univ _,?_⟩
    change finProdFinEquiv.symm (Fin.castLE hn (i.name.symm (i.name u))) = _
    rw [Equiv.symm_apply_apply]
    exact finProdFinEquiv.symm_apply_apply j

def paddingBit (i : Index I) (j : Fin n × Fin k) :
    Code (fun x : Panel n k => if (finProdFinEquiv j).val < i.count then false else
      x j.1 j.2) 6 := by
  by_cases h : (finProdFinEquiv j).val < i.count
  · exact (fixed false (Panel n k)).same (by intro x; rw [if_pos h])
  · exact (wire (A:=Panel n k) (j.1,j.2,())).same (by intro x; rw [if_neg h];rfl)

def padding (i : Index I) (hn : i.count ≤ n*k) :
    Code (paddingOK (layoutOf i hn)) (34200*(n*k+1)) := by
  let z := (Index.fin n).prod (Index.fin k)
  refine ((noneSet z (v:=fun j (x:Panel n k) =>
    if (finProdFinEquiv j).val < i.count then false else x j.1 j.2)
    (paddingBit i)).same (v:=paddingOK (layoutOf i hn)) ?_).weaken ?_
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [paddingOK,decide_eq_true_eq,in_layout]
    apply forall_congr'
    intro j
    split <;> simp_all
  · simp only [z,Index.fin,Index.prod]
    omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
