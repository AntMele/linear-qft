import UnitaryQFT.Compact.Counts

/-! We mark the outputs with one active sender. Each sender reads a constant number of these bits to decide whether to move. -/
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


structure Valid (a : Ports m n d) (b : ℕ) (R : ℝ) : Prop where
  positive : 0 < d
  spread : (graph a).Expands d R
  regular : (graph a).Regular d
  bounded : ∀ j, ((graph a).row j).card < 2^b
  fewer : n ≤ m

open Code

theorem loads_val (h : Valid a b R) (x : Marks m) (j : Fin n) :
    (loads a b x j).val = (support x ∩ (graph a).row j).card := by
  have hh : (support x ∩ (graph a).row j).card < 2^b :=
    lt_of_le_of_lt (card_le_card inter_subset_right) (h.bounded j)
  rw [loads,ZMod.val_natCast,Nat.mod_eq_of_lt hh]

def loadCost (d b : ℕ) := d*(133*b+1)+b+(9*(7*b+68100*(b+1))+7)

def freeCode (a : Ports m n d) (b : ℕ) (h : Valid a b R) :
    Code (free a) (m*loadCost d b) := by
  let c := vector (Index.fin n)
    (v:=fun j (y : Fin n → Word b) => decide ((y j).val = 1))
    (fun j => (eqConst b 1).pre (reads_item j _) (wordOrder b))
  let p := (countCode b a h.regular).thenDo ((Index.fin n).bits b) c
  refine (p.same (v:=free a) ?_).weaken ?_
  · intro x
    funext j
    simp only [loads_val h,free]
  · change n*b + m*d*(133*b+1) + n*(9*(7*b+68100*(b+1))+7) ≤ _
    unfold loadCost
    calc
      _ ≤ m*b + m*d*(133*b+1) + m*(9*(7*b+68100*(b+1))+7) := by have := h.fewer; gcongr
      _ = _ := by ring

abbrev Panel (m n : ℕ) := Marks m × Marks n

def tests (a : Ports m n d) (x : Panel m n) (i : Fin m) (k : Fin d) : Bool :=
  x.1 i && x.2 (a i k) && decide (∀ q : Fin d, q < k → x.2 (a i q) = false)

def pending (a : Ports m n d) (x : Panel m n) (i : Fin m) : Bool :=
  x.1 i && decide (∀ q : Fin d, x.2 (a i q) = false)

def testCode (a : Ports m n d) (i : Fin m) (k : Fin d) :
    Code (fun x => tests a x i k) (d*34200+34200) := by
  let c := noneSet (n:=6) (Index.fin d)
    (v:=fun q (x : Panel m n) => if q < k then x.2 (a i q) else false)
    (fun q => by
      by_cases h : q < k
      · simp only [h,↓reduceIte]
        exact wire (A:=Panel m n) (Sum.inr (a i q,()))
      · simp only [h,↓reduceIte]
        exact fixed false (Panel m n))
  let t : Code (fun x : Panel m n => x.1 i && x.2 (a i k)) (6+6+39) :=
    (wire (A:=Panel m n) (Sum.inl (i,()))).meet (wire (A:=Panel m n) (Sum.inr (a i k,())))
  refine ((t.meet c).same (v:=fun x => tests a x i k) ?_).weaken ?_
  · intro x; simp [tests]
  · simp only [Index.fin]; omega

def pendingCode (a : Ports m n d) (i : Fin m) :
    Code (fun x => pending a x i) (d*34200+34200) := by
  let c := noneSet (n:=6) (Index.fin d) (v:=fun q (x : Panel m n) => x.2 (a i q))
    (fun q => wire (A:=Panel m n) (Sum.inr (a i q,())))
  refine (((wire (A:=Panel m n) (Sum.inl (i,()))).meet c).same
    (v:=fun x => pending a x i) ?_).weaken ?_
  · intro x; apply Bool.eq_iff_iff.mpr; simp [pending]
  simp only [Index.fin]; omega

end Compact

end UnitaryQFT.Preprocessing.Wired
