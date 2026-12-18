import LinearQFT.Compiler.Spend

/-! Each angle has a reusable catalyst and a second qubit which can be replenished. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

abbrev Cell := Bool × Bool

def amp (c : ℂ) (b : Bool) : ℂ := if b then c else 1

def phase (c : ℂ) := Matrix.diagonal (amp c)

def cat (c : ℂ) : Ket Bool := fun b => sc 1 * amp c b

theorem cat_len (c : ℂ) (hc : ‖c‖ = 1) : len (cat c) = 1 := by
  apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
  rw [len_sq,Fintype.sum_bool]
  norm_num [cat,amp,norm_mul,hc,norm_sc_sq]

/-- The first bit always carries the catalyst. A false flag means
the second bit has been returned to the plus state. -/
def cell (c : ℂ) (full : Bool) := pairKet (cat c) (cat (if full then c else 1))

theorem cell_len (c : ℂ) (hc : ‖c‖ = 1) (b : Bool) : len (cell c b) = 1 := by
  cases b <;> simp [cell,pair_len,cat_len,hc]

structure Phases (I : Type) where
  z : I → ℂ
  unit : ∀ i, ‖z i‖ = 1

namespace Phases
variable {I : Type} [Fintype I] [DecidableEq I]

def omitAt (C : Phases I) (i : I) : Phases (ExceptAt i) :=
  ⟨fun j => C.z j.val, fun j => C.unit j.val⟩

def pack (C : Phases I) : Bank where
  W := I → Cell
  Profile := I → Bool
  state s := bundle (fun i => cell (C.z i) (s i))
  unit s := by simp [bundle_len, cell_len _ (C.unit _)]
  empty s := ∑ i, if s i then 0 else 1

def full (I : Type) : I → Bool := fun _ => true

theorem full_empty (C : Phases I) : C.pack.empty (full I) = 0 := by simp [pack,full]

theorem split (C : Phases I) (s : I → Bool) (i : I) (a : I → Cell) :
    C.pack.state s a =
      cell (C.z i) (s i) (a i) * (C.omitAt i).pack.state (rest i s) (fun j => a j.val) :=
  Fintype.prod_eq_mul_prod_subtype_ne (fun j => cell (C.z j) (s j) (a j)) i

theorem count (C : Phases I) (s : I → Bool) (i : I) :
    C.pack.empty s = (if s i then 0 else 1) + (C.omitAt i).pack.empty (rest i s) :=
  Fintype.sum_eq_add_sum_subtype_ne (fun j => if s j then (0:ℕ) else 1) i

omit [Fintype I] in
theorem rest_insert (i : I) (b : Bool) (x : ExceptAt i → Bool) :
    rest i (insertBit i b x) = x := funext (insert_other i b x)

def access (C : Phases I) (s : I → Bool) (i : I) (b : Bool) :
    Access C.pack (C.omitAt i).pack Cell s (cell (C.z i) (s i)) (cell (C.z i) b) where
  e := Equiv.piSplitAt i (fun _ => Cell)
  wires := cut_wire i Cell
  base := rest i s
  finish x := insertBit i b x
  before a := C.split s i a
  after x a := by
    have hh := C.split (insertBit i b x) i a
    rw [insert_self,rest_insert] at hh
    exact hh
  multiplier := if b then 1 else 5/4
  ge := by split <;> norm_num
  account x t := by
    unfold Bank.value credit
    rw [C.count _ i,insert_self,rest_insert,pow_add,mul_div_assoc]
    cases b <;> simp

end Phases

end LinearQFT.Compiler
