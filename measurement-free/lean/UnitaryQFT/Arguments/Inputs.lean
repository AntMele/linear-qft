import UnitaryQFT.Arguments.Padding

/-! Read the shift and the two random selectors from their input registers. The computed arguments agree with the integer formulas reduced modulo the word size. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace Arguments

variable {A I J O K : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
  {s n m a b d : ℕ}
variable {G H : Matrix J I ℤ} {C P : Matrix O J ℤ} {E : Matrix K J ℤ}
  {g : Net (I ⊕ I) J} {c t : Net J O} {e : Net J K} {l : ℕ}

def inputs (i : Index I) (j : Index J) (o : Index O) (k : Index K)
    (s l : ℕ) (g : Net (I ⊕ I) J) (c t : Net J O) (e : Net J K) :
    Plan (RandomSource I J O K s l) (Outputs I J K s) :=
  evaluate i j o k s g c t e
    (Plan.fromRead (i.bits s) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl u))))))
    (Plan.fromRead (i.bits s) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr u))))))
    (Plan.fromRead (j.bits s) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inr u)))))
    (fun u => Sum.inr (Sum.inl (Sum.inr u)))
    (Plan.fromRead (k.bits s) (fun u => Sum.elim Sum.inl (fun w => Sum.inr (Sum.inr w))
      (padRows (I:=K) l s u)))

theorem inputs_valid (i : Index I) (j : Index J) (o : Index O) (k : Index K)
    (s l : ℕ) (hg : g.Prints (encoder G H) a) (hc : c.Prints C b)
    (ht : t.Prints P d) (he : e.Prints E n) :
    Valid s (inputs i j o k s l g c t e) (selected G H C P E)
      (3000*(i.count+j.count+o.count+k.count+a+b+d+n)) := by
  let D := RandomSource I J O K s l
  have hx : Reads (A:=D) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl u)))))
      (fun z : D => z.1.1.1.1) := fun _ _ => rfl
  have hy : Reads (A:=D) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr u)))))
      (fun z : D => z.1.1.1.2) := fun _ _ => rfl
  have hr : Reads (A:=D) (fun u => Sum.inr (Sum.inl (Sum.inl (Sum.inr u))))
      (fun z : D => z.1.1.2) := fun _ _ => rfl
  have hw : Reads (A:=D) (fun u => Sum.inr (Sum.inl (Sum.inr u))) (fun z : D => z.1.2) := fun _ _ => rfl
  have hz := (padRows_read (I:=K) l s).comp
    (reads_right (Encoding.Source I J s × (O → Bool)) (V K l))
  apply (evaluate_has i j o k hg hc ht he (copied hx (i.bits s))
    (copied hy (i.bits s)) (copied hr (j.bits s)) hw (copied hz (k.bits s))).congr
  intro z
  simp only [selected,extra,Encoding.words,encShift,shiftedArgs,shifted,reduce_add,← mulVec_smul,
    apply_reduce,reduce_neg,align_reduce,reduce_reps]

end Arguments

end UnitaryQFT.Preprocessing.Wired
