import UnitaryQFT.BitPlans.Code

/-! Boolean combinations use separate copies of the input bits, even when both refer to the same wire. -/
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
open Arguments

def bitsTwo := joinOrder boolOrder boolOrder

def andGate : Code (fun z : Bool × Bool => z.1 && z.2) 37 := by
  refine ⟨conjunction boolOrder (fun _ => ()) (fun _ => ()),?_,conjunction_cost _ _ _⟩
  apply conjunction_has
  rintro ⟨x,y⟩ ⟨⟩
  rfl

def xorGate : Code (fun z : Bool × Bool => z.1 ^^ z.2) 12 := by
  let c := copy (A:=Bool × Bool) (B:=Bool) boolOrder leftRead
  let t := copy (A:=Bool × Bool) (B:=Bool) boolOrder rightRead
  refine ⟨Plan.clean (seq c t),?_,Plan.clean_cost ((copy_size _ _).seq (copy_size _ _))⟩
  apply Plan.clean_has (((reads_left Bool Bool).copy boolOrder).thenMove
    ((reads_right Bool Bool).copy boolOrder))
  intro i
  refine Prod.ext rfl (bit_ext ?_)
  rintro ⟨⟩
  simp

variable {x y : A → Bool}

@[inline] def meet (p : Code x n) (q : Code y m) :
    Code (fun z => x z && y z) (n+m+39) :=
  ((p.both q).thenDo bitsTwo andGate).weaken (by omega)

@[inline] def xor (p : Code x n) (q : Code y m) :
    Code (fun z => x z ^^ y z) (n+m+14) :=
  ((p.both q).thenDo bitsTwo xorGate).weaken (by omega)

@[inline] def inv (p : Code x n) : Code (fun z => !x z) (n+20) :=
  ((p.xor (fixed true A)).same (v:=fun z => !x z) (by intro z; simp)).weaken (by omega)

@[inline] def disj (p : Code x n) (q : Code y m) :
    Code (fun z => x z || y z) (n+m+99) :=
  ((p.inv.meet q.inv).inv.same (v:=fun z => x z || y z) (by intro z; simp)).weaken (by omega)

@[inline] def choose {b : A → Bool} (p : Code b k) (t : Code x n) (e : Code y m) :
    Code (fun z => if b z then x z else y z) (2*k+n+m+197) :=
  (((p.meet t).disj (p.inv.meet e)).same (v:=fun z => if b z then x z else y z)
    (by intro z; cases hb : b z <;> simp [hb])).weaken (by omega)

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
