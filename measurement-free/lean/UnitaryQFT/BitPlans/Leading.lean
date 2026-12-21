import UnitaryQFT.BitPlans.Quantify
import UnitaryQFT.Encoding.CompareLeading

/-! Compare a word to a moving threshold by expanding the binary length and reading one carry bit. -/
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

def hi (m : ℕ) : Code (hiMask m) (6*(m+3)) := by
  let r : Read (Fin m → Bool) (Word (m+3)) := fun i =>
    if h : (i : Fin (m+3)).val < m then .inr (Fin.rev ⟨i.val,h⟩,()) else .inl false
  apply read (r:=r) _ (wordOrder _)
  intro x i
  change Fin (m+3) at i
  have he : atBit (hiMask m x) i =
      if h : i.val < m then x (Fin.rev ⟨i.val,h⟩) else false :=
    congrFun ((bitsEquiv (m+3)).apply_symm_apply _) i
  rw [he]
  unfold r
  split <;> rfl

def unary (m s : ℕ) :
    Code (fun x : Word s => thermometer m x.val) (m*(307000*(s+1))) := by
  let t (j : Fin m) : Code (fun x : Word s => decide (j.val < x.val)) (34000*(s+1)+20) :=
    (leConst s j.val).inv.same (by intro x; apply Bool.eq_iff_iff.mpr; simp)
  refine (vector (Index.fin m) (v:=fun (j:Fin m) (x:Word s) => decide (j.val < x.val)) t).weaken
    (Nat.mul_le_mul_left m ?_)
  omega

def top (s : ℕ) (j : Fin s) : Code (fun x : Word s => bit x j) 6 :=
  read (r:=fun _ => .inr j) (fun _ _ => rfl) boolOrder

def above (m s : ℕ) :
    Code (fun z : Word s × Word m => !(leading z.1.val z.2)) (950000*(m+1)*(s+1)) := by
  let h := ((unary m s).thenDo (flags (Index.fin m)) (hi m)).pre
    (reads_left (Word s) (Word m)) (wordOrder s)
  let x := (liftWidth m (m+3)).pre (reads_right (Word s) (Word m)) (wordOrder m)
  let y := constant (Word s × Word m) (m+3) (2^m)
  let z := (x.plus y).plus ((h.plus h).plus h)
  let c := z.thenDo (wordOrder (m+3)) (top (m+3) ⟨m+2,by omega⟩)
  refine (c.same (v:=fun z => !(leading z.1.val z.2)) ?_).weaken ?_
  · intro j
    convert compareAdd_bit j.1.val j.2 using 1
    unfold compareAdd
    push_cast
    rfl
  · simp only [Index.fin]
    ring_nf
    omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
