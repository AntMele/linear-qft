import LinearQFT.BitCode.Read
import LinearQFT.BitCode.Row
import LinearQFT.BitCode.Finish

/-! One finite bit machine returns a neighbor in precisely the increasing order used by the decoder. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Lookup
open Expanders Block

variable (K : Seed) {p : ℕ}

def middle (r : ℕ) := Affine.program (maps (r := r))

theorem middle_run (z : Column p K.r) (a : Expanders.Port) (i k w : Stack) :
    let s := rest (96*K.r) (leftIndex p K.r z).val
    (middle K.r).Runs (z.2,a) (deck i (Stream.clock p) s k [] [] w) (z.2,a)
      (deck i [] (s.drop (p*2)) k [] []
        ((pad (p*2) (pointIndex p (endpoint a.1 z)).val).reverse ++ w)) (6*p+1) := by
  intro s
  rw [← calculated]
  exact Affine.compute maps p (z.2,a) i k s w z.1.1.val z.1.2.val
    (by rw [show val s = _ from center_bits z,index_pad])

def fill : Block (Tag K.r) (Tag K.r) :=
  ((writeBits .workA (96*K.r-7) (localCheck K)).seq (middle K.r)).seq
    (writeBits .workA 5 high)

def fillCost (r p : ℕ) := (96*r-7+1)+(6*p+1)+6

theorem fill_run (z : Column p K.r) (a : Expanders.Port) (i k : Stack) :
    let s := rest (96*K.r) (leftIndex p K.r z).val
    (fill K).Runs (z.2,a) (deck i (Stream.clock p) s k [] [] []) (z.2,a)
      (deck i [] (s.drop (p*2)) k [] [] (rowBits K z a).reverse) (fillCost K.r p) := by
  intro s
  let q := (z.2,a)
  let lo := (pad (96*K.r-7) (localCheck K q)).reverse
  let mid := (pad (p*2) (pointIndex p (endpoint a.1 z)).val).reverse
  have hl : (writeBits .workA (96*K.r-7) (localCheck K)).Runs q
      (deck i (Stream.clock p) s k [] [] []) q
      (deck i (Stream.clock p) s k [] [] lo) (96*K.r-7+1) := by
    simpa [lo] using write_bits (t := .workA) (by decide)
      (96*K.r-7) (localCheck K) q (s := deck i (Stream.clock p) s k [] [] []) rfl
  have hh : (writeBits .workA 5 high).Runs q
      (deck i [] (s.drop (p*2)) k [] [] (mid ++ lo)) q
      (deck i [] (s.drop (p*2)) k [] [] (rowBits K z a).reverse) 6 := by
    simpa [rowBits,mid,lo,q,high,List.reverse_append,List.append_assoc] using
      write_bits (t := .workA) (by decide) 5 high q
        (s := deck i [] (s.drop (p*2)) k [] [] (mid ++ lo)) rfl
  exact (hl.seq (middle_run K z a i k lo)).seq hh

def program : Block Unit Unit := ((read K.r).seq (fill K)).seq (Finish.program _)

def steps (r p : ℕ) := setupCost r + fillCost r p + (2*(96*r-7+(p*2+5))+3)

theorem query (z : Column p K.r) (a : Expanders.Port) :
    ((program K).machine ()).Returns
      (arguments p (count p K.r) (leftIndex p K.r z).val (portIndex a).val)
      (rightIndex p K.r (K.edge z a)).val 0 (steps K.r p) := by
  let i := encode p
  let k := rest 10 (portIndex a).val
  let s := rest (96*K.r) (leftIndex p K.r z).val
  have h := Finish.done (Tag K.r) i (s.drop (p*2)) k (z.2,a) (row_value K z a)
  rw [row_length] at h
  exact (program K).returns () (((read_all z a).seq (fill_run K z a i k)).seq h) rfl rfl

end Lookup

end LinearQFT.BitCode
