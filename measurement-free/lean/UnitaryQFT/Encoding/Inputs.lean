import UnitaryQFT.Encoding.Arrays

/-! The four vectors in the shift of Appendix D. The inputs of the
encoder are (Y,x), in this order. In particular we use the shifted Y
and the original x when computing the last vector. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Reg D]
  {s c d a b : ℕ}

def words (s : ℕ) (u : Args I J) : Input I s × Input J s :=
  ((reduce s u.X, reduce s u.Y),(reduce s u.U, reduce s u.Z))

omit [DecidableEq I] [Fintype I] [DecidableEq J] in
theorem apply_transpose (G H : Matrix J I ℤ) (r : V J s) :
    applyWords (encoder G H)ᵀ r = Sum.elim (applyWords Gᵀ r) (applyWords Hᵀ r) := by
  funext i
  cases i <;> rfl

omit [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem apply_join (G H : Matrix J I ℤ) (x y : V I s) :
    applyWords (encoder G H) (Sum.elim x y) = applyWords G x + applyWords H y := by
  funext i
  simp [applyWords,encoder,Fintype.sum_sum_type]

theorem eval_join {G H : Matrix J I ℤ} (hg : Network (encoder G H) c)
    {x y : D → V I s} (hx : Eval s x a) (hy : Eval s y b) :
    Eval s (fun z => applyWords G (x z) + applyWords H (y z)) (a+b+c) := by
  simpa only [apply_join] using (((hx.pair hy).map join_proj).apply hg)

theorem eval_split {G H : Matrix J I ℤ} (hg : Network (encoder G H)ᵀ c)
    {r : D → V J s} (hr : Projection r) :
    Eval s (fun z => applyWords Gᵀ (r z)) c ∧ Eval s (fun z => applyWords Hᵀ (r z)) c := by
  have hc := (Eval.proj hr).apply hg
  rw [zero_add] at hc
  have pa : Projection (fun x : V (I ⊕ I) s => x ∘ Sum.inl) :=
    projArray fun i => projAt (Sum.inl i)
  have pb : Projection (fun x : V (I ⊕ I) s => x ∘ Sum.inr) :=
    projArray fun i => projAt (Sum.inr i)
  exact ⟨hc.map pa, hc.map pb⟩

omit [DecidableEq J] in
theorem apply_skew (M : Matrix J J ℤ) (r : V J s) :
    applyWords (M-Mᵀ) r = applyWords M r + -applyWords Mᵀ r := by
  funext j
  simp [applyWords,sum_add_distrib,sum_neg_distrib,sub_eq_add_neg,add_mul]

theorem eval_skew {M : Matrix J J ℤ} (hm : Both M d)
    {r : D → V J s} (hr : Projection r) :
    Eval s (fun z => applyWords (M-Mᵀ) (r z)) (2*d+2*Fintype.card J+1) := by
  have h := ((Eval.proj hr).apply hm.1).add ((Eval.proj hr).apply hm.2).neg
  simp only [apply_skew]
  convert h using 1
  omega

def shiftCost (c a n m : ℕ) := 4*c+a+3*n+2*m+1

/-- This version allows the skew contribution Lr to be any computed
function, including one that depends on a separate register of mask bits. -/
theorem eval_shift {G H : Matrix J I ℤ} (hg : Both (encoder G H) c)
    {x y : D → V I s} {r : D → V J s} {L : D → Matrix J J ℤ}
    (hx : Projection x) (hy : Projection y) (hr : Projection r)
    (hl : Eval s (fun z => applyWords (L z) (r z)) a) :
    Eval s (fun z => words s (shifted G H (L z) (reps (x z)) (reps (y z)) (reps (r z))))
      (shiftCost c a (Fintype.card I) (Fintype.card J)) := by
  obtain ⟨hgx,hgy⟩ := eval_split hg.2 hr
  have hu := (Eval.proj hx).add hgx
  have hv := (Eval.proj hy).add hgy
  have hz := (eval_join hg.1 hv (Eval.proj hx)).add hl
  have h := (hu.pair hv).pair ((Eval.proj hr).neg.pair hz)
  simp only [words,shifted,reduce_add,reduce_neg,apply_reduce,reduce_reps]
  convert h using 1
  unfold shiftCost
  omega

/-- The basis inputs and all four word vectors for one summand. -/
abbrev Source (I J : Type) (s : ℕ) := Input I s × V J s

def shiftedArgs (G H : Matrix J I ℤ) (M : Matrix J J ℤ) (z : Source I J s) :=
  shifted G H (M-Mᵀ) (reps z.1.1) (reps z.1.2) (reps z.2)

theorem eval_shifted {G H : Matrix J I ℤ} (hg : Both (encoder G H) c)
    {M : Matrix J J ℤ} (hm : Both M d) (s : ℕ) :
    Eval s (fun z : Source I J s => words s (shiftedArgs G H M z))
      (shiftCost c (2*d+2*Fintype.card J+1) (Fintype.card I) (Fintype.card J)) :=
  eval_shift (L := fun _ => M-Mᵀ) hg
    (Projection.fst.comp Projection.fst) (Projection.snd.comp Projection.fst)
    Projection.snd (eval_skew hm Projection.snd)

end UnitaryQFT.Encoding
