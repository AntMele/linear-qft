import UnitaryQFT.Encoding.Inputs

/-! The encoded shift and its compensating pairs in Appendix J.
The first new input is obtained by padding low bits with zeros. The second
is the negative of the encoder applied to U, reduced modulo 2^s. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {I J K D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] [Reg D] {s k c d : ℕ}

def align (s : ℕ) (z : V K k) : V K s := fun i => scaled s k (z i).val

theorem projAlign (s k : ℕ) (K : Type) [Fintype K] [DecidableEq K] :
    Projection (fun z : V K k => align s z) :=
  projArray fun i => (Projection.scaledWord k s k).comp (projAt i)

omit [Fintype K] [DecidableEq K] in
theorem align_reduce (s : ℕ) (z : V K k) :
    reduce s ((2:ℤ)^(s-k) • reps z) = align s z := by
  funext i
  simp [align,reduce,reps,scaled]

abbrev Outputs (I J K : Type) (s : ℕ) := (Input I s × Input J s) × Input K s

def extra (s : ℕ) (E : Matrix K J ℤ) (a : Args I J) (z : V K k) : Outputs I J K s :=
  (words s (encShift s E a z), align s z, reduce s (-(E *ᵥ a.U)))

omit [Fintype I] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem extra_compensating (f : Pair s → ℂ) (E : Matrix K J ℤ) (a : Args I J)
    (j : ℕ) (z : V K (j+1)) (i : K) :
    f ((extra s E a z).2.1 i,(extra s E a z).2.2 i) =
      compensating f E a j i (z i) := by
  simp [extra,compensating,reduce,align]

def extraCost (c d m k : ℕ) := 3*d+2*c+m+k+1

theorem eval_extra {E : Matrix K J ℤ} (he : Both E c)
    {a : D → Args I J} {z : D → V K k}
    (h : Eval s (fun x => words s (a x)) d) (hp : Projection z) :
    Eval s (fun x => extra s E (a x) (z x))
      (extraCost c d (Fintype.card J) (Fintype.card K)) := by
  have hp' : Eval s (fun x => align s (z x)) 0 := Eval.proj ((projAlign s k K).comp hp)
  have hc := (h.map (Projection.snd.comp Projection.snd)).add (hp'.apply he.2)
  have hd := ((h.map (Projection.fst.comp Projection.snd)).apply he.1).neg
  have hleft := (h.map (projPair Projection.fst (Projection.fst.comp Projection.snd))).pair hc
  have hl := hleft.map (projPair (Projection.fst.comp Projection.fst)
    (projPair (Projection.snd.comp Projection.fst) Projection.snd))
  have hall := hl.pair (hp'.pair hd)
  simp only [extra,words,encShift,reduce_add,← mulVec_smul,apply_reduce,
    reduce_neg,align_reduce]
  convert hall using 1
  unfold extraCost
  omega

/-- In particular, the first extra operation really adds the transpose
of E applied to the shifted words, even for an arbitrary initial Z. -/
theorem extra_shift_gates {E : Matrix K J ℤ} (he : Both E c) (s k : ℕ) :
    let b := shearBudget s c (Fintype.card J)
    Gates 3 (move (fun v : V K k × V J s =>
      (v.1, reduce s (reps v.2 + (2:ℤ)^(s-k) • (Eᵀ *ᵥ reps v.1))))) b b := by
  have hc := (network he.2 s).pre (projAlign s k K)
  apply (shear_of_compute hc).gate.congr
  apply congrArg move
  funext v
  simp only [shear,useOn,reduce_add,reduce_reps,← mulVec_smul,apply_reduce,align_reduce]

end UnitaryQFT.Encoding
