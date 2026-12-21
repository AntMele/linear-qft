import UnitaryQFT.Encoding.Mask

/-! The matrix of Appendix J with coherent selector bits. Its three
blocks may be described together by stacking their encoders in C and
their corresponding repetitions in P. Only the diagonal is random. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 1024

variable {I J O K D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K] [Reg D]
  {s k c d e : ℕ}

def randomMap (C P : Matrix O J ℤ) (w : O → Bool) : Matrix J J ℤ :=
  Pᵀ * (diagonal (fun i => if w i then (1:ℤ) else 0) * C)

omit [DecidableEq J] [Fintype J] in
theorem random_transpose (C P : Matrix O J ℤ) (w : O → Bool) :
    (randomMap C P w)ᵀ = randomMap P C w := by
  simp only [randomMap, transpose_mul, diagonal_transpose, transpose_transpose, Matrix.mul_assoc]

omit [DecidableEq J] in
theorem random_apply (C P : Matrix O J ℤ) (w : O → Bool) (x : V J s) :
    applyWords (randomMap C P w) x = applyWords Pᵀ (mask w (applyWords C x)) := by
  rw [randomMap,apply_mul,apply_mul]
  congr 1
  funext i
  cases h : w i <;> simp [applyWords,mask,diagonal_apply,ite_mul,h]

theorem eval_random {C P : Matrix O J ℤ} (hc : Network C d) (hp : Network Pᵀ e)
    {w : D → O → Bool} {r : D → V J s} (hw : Projection w) (hr : Projection r) :
    Eval s (fun z => applyWords (randomMap C P (w z)) (r z))
      (d+(Fintype.card O+1)+e) := by
  have ha := (Eval.proj hw).pair ((Eval.proj hr).apply hc)
  simp only [zero_add] at ha
  have hm : Eval s (fun z => mask (w z) (applyWords C (r z))) (d+(Fintype.card O+1)) := by
    rw [Eval, Nat.add_mul]
    exact Computes.seq ha (eval_mask (w := Prod.fst) (x := Prod.snd)
      Projection.fst Projection.snd)
  simp only [random_apply]
  exact hm.apply hp

def skewCost (d e l m : ℕ) := 2*(d+e+l+1)+2*m+1

theorem eval_random_skew {C P : Matrix O J ℤ} (hc : Both C d) (hp : Both P e)
    {w : D → O → Bool} {r : D → V J s} (hw : Projection w) (hr : Projection r) :
    Eval s (fun z => applyWords (randomMap C P (w z)-(randomMap C P (w z))ᵀ) (r z))
      (skewCost d e (Fintype.card O) (Fintype.card J)) := by
  have h := (eval_random hc.1 hp.2 hw hr).add (eval_random hp.1 hc.2 hw hr).neg
  simp only [apply_skew]
  simp only [random_transpose]
  convert h using 1
  unfold skewCost
  omega

/-- A row of P simply reads the input at the specified index. This
covers repeated wires, even when the repetition counts are unequal. -/
def repeatRows (p : O → J) : Matrix O J ℤ :=
  Matrix.of fun i j => if p i = j then 1 else 0

omit [DecidableEq O] in
theorem repeat_both (p : O → J) : Both (repeatRows p) (Fintype.card O) := by
  have h : wires (repeatRows p) = Fintype.card O := by
    unfold wires
    rw [sum_comm]
    simp [repeatRows,apply_ite Int.natAbs]
  rw [← h]
  apply both_layer
  intro i j
  simp [repeatRows]
  tauto

abbrev RandomSource (I J O K : Type) (s k : ℕ) :=
  (Source I J s × (O → Bool)) × V K k

def selected (G H : Matrix J I ℤ) (C P : Matrix O J ℤ) (E : Matrix K J ℤ)
    (x : RandomSource I J O K s k) : Outputs I J K s :=
  extra s E (shiftedArgs G H (randomMap C P x.1.2) x.1.1) x.2

def randomCost (s c d e n m l p : ℕ) :=
  writeCost s (extraCost c (shiftCost c (skewCost d e l m) n m) m p) (n+m+p)

/-- Simultaneous implementation on all mask, shift and data inputs.
The first vector is (X,Y), the second is (U,Z+Eᵀz) with z aligned to
the word width, and the third supplies the compensating pairs. -/
theorem random_gates {G H : Matrix J I ℤ} {E : Matrix K J ℤ}
    (hg : Both (encoder G H) c) (he : Both E c)
    {C P : Matrix O J ℤ} (hc : Both C d) (hp : Both P e) (s k : ℕ) :
    let b := randomCost s c d e (Fintype.card I) (Fintype.card J) (Fintype.card O) (Fintype.card K)
    Gates 3 (move (write (selected (s := s) (k := k) G H C P E))) b b := by
  let A := RandomSource I J O K s k
  let m := fun x : A => randomMap C P x.1.2
  let a := fun x : A => shiftedArgs G H (m x) x.1.1
  have hsrc : Projection (fun x : A => x.1.1) := Projection.fst.comp Projection.fst
  have hr := Projection.snd.comp hsrc
  have hw : Projection (fun x : A => x.1.2) := Projection.snd.comp Projection.fst
  have hs := eval_shift (L := fun x => m x - (m x)ᵀ) hg
    (Projection.fst.comp (Projection.fst.comp hsrc))
    (Projection.snd.comp (Projection.fst.comp hsrc)) hr (eval_random_skew hc hp hw hr)
  exact combined_gates (a := a) he hs (Projection.snd (B := V K k))

end UnitaryQFT.Encoding
