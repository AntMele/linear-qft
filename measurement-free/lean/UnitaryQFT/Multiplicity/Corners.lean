import UnitaryQFT.Multiplicity.Rank

/-! Only the positive counts give rise to a comparison. The jth selected entry must be at least j+1. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


def edge (z : Pair g g p) (i : Fin g) :=
  decide ((z.1 i).val = 0) || !decide ((z.2 i).val ≤ i.val)

def check (q : ℕ) (z : Pair g K p) := decide (∀ i, edge (z.1,look q z) i = true)

theorem check_iff (z : Pair g K p) (hk : degree z.1 ≤ K) (hq : K ≤ 2^q) :
    check q z = true ↔ corners (values z.1) (values z.2) := by
  have he (i : Fin g) : (z.1 i).val ≤ K :=
    (entry_le (values z.1) i).trans hk
  have hv (i : Fin g) (hi : 0 < (z.1 i).val) (h : (z.1 i).val ≤ K) :
      look q z i = z.2 ⟨(z.1 i).val-1,by omega⟩ := by
    have hh := index_eq hi h hq
    unfold look pick
    simp only [Function.comp_apply]
    rw [dif_pos (show (index q (z.1 i)).val < K by omega)]
    exact congrArg z.2 (Fin.ext hh)
  simp only [check,decide_eq_true_eq,edge,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    not_le,corners,values]
  constructor
  · intro hs i hi h
    have ht := (hs i).resolve_left (Nat.ne_of_gt hi)
    rwa [hv i hi h] at ht
  · intro hs i
    by_cases hz : (z.1 i).val = 0
    · exact Or.inl hz
    have hi := Nat.pos_of_ne_zero hz
    rw [hv i hi (he i)]
    exact Or.inr (hs i hi (he i))

def edgeCode (p : ℕ) (i : Fin g) :
    Code (fun z : Pair g g p => edge z i) (110000*(p+1)) := by
  let z := Wires.root (Pair g g p)
  let a := (z.fst.idx i).project (wordOrder p) (eqConst p 0)
  let b := (z.snd.idx i).project (wordOrder p) (leConst p i.val)
  exact (a.disj b.inv).weaken (by omega)

def priceCheck (c : Compact.Machine) (g K p q : ℕ) :=
  g*p+g*p+(6*(g*p)+lookupCost c g K p q)+(g*(9*(110000*(p+1))+34288)+34100)

def checkCode (h : Select.allowance c*(g+1)*(q+2)^5 ≤ 2^q) :
    Code (check (g:=g) (K:=K) (p:=p) q) (priceCheck c g K p q) := by
  let a := (Wires.root (Pair g K p)).fst.read (arr (wordOrder p) g)
  let u := every (Index.fin g) (v:=fun i (z : Pair g g p) => edge z i) (edgeCode p)
  refine ((a.both (lookCode h)).thenDo (joinOrder (arr (wordOrder p) _) (arr (wordOrder p) _)) u).same ?_
  intro x;apply Bool.eq_iff_iff.mpr;simp only [check,decide_eq_true_eq];rfl

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
