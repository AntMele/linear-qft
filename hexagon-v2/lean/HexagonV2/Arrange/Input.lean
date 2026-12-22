import HexagonV2.Arrange.Wrap

/-!
# Inverting the simultaneous additions

The incoming carry at each position is a function of one bit.
We compute all these functions first, then scan them in parallel.
Once the carries are known, the original digits and offsets follow
by wordwise subtractions.
-/

noncomputable section
namespace HexagonV2.Arrange
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev In (q g : ℕ) := Source (2^q) g
abbrev Out (q g : ℕ) := Middle (2^q) g
abbrev Two (q g : ℕ) := Row q (g+1) × Row q g

def leftDigits (q g : ℕ) : In q g ≃ Two q g :=
  (digits (2^q) (g+1)).prodCongr (Equiv.refl _)

theorem left_layout (q g : ℕ) : Wiring (leftDigits q g) :=
  (digits_layout q _).prod (Wiring.refl _)

def assembled (q g : ℕ) : Two q g ≃ Out q g where
  toFun x := (fun i => pair (x.1 i.succ) (x.2 i),x.1 0)
  invFun y := (Fin.cons y.2 (Overlap.high y),fun i => ((Overlap.join _).symm (y.1 i)).2)
  left_inv x := by
    refine Prod.ext (funext ?_) (funext ?_)
    · refine Fin.cases ?_ (fun i => ?_)
      · simp
      simp only [Fin.cons_succ,Overlap.high]
      exact congrArg Prod.fst ((Overlap.join _).symm_apply_apply (x.1 i.succ,x.2 i))
    · intro i
      exact congrArg Prod.snd ((Overlap.join _).symm_apply_apply (x.1 i.succ,x.2 i))
  right_inv y := by
    refine Prod.ext (funext ?_) (by simp)
    intro i
    simp only [Fin.cons_succ,Overlap.high]
    exact (Overlap.join _).apply_symm_apply _

theorem assembly_layout (q g : ℕ) : Wiring (assembled q g) := by
  rintro (⟨i,u⟩|u)
  · obtain ⟨j,hj⟩ := join_layout q u
    rcases j with j|j
    · exact ⟨Sum.inl (i.succ,j),fun x => hj (x.1 i.succ,x.2 i)⟩
    · exact ⟨Sum.inr (i,j),fun x => hj (x.1 i.succ,x.2 i)⟩
  · exact ⟨Sum.inl (0,u),fun _ => rfl⟩

def advance (x : Two q g) : Two q g := (afterHigh x.1 x.2,afterLow x.1 x.2)

theorem literal (x : In q g) :
    assembled q g (advance (leftDigits q g x)) = Overlap.input (2^q) g x := by
  let w := digit x.1
  refine Prod.ext (funext fun i => ?_) ?_
  · change pair (afterHigh w x.2 i.succ) (afterLow w x.2 i) =
      pair (w i.succ) (x.2 i) + ↑(w i.castSucc).val
    rw [pair_transfer]
    simp only [afterHigh,labels,Fin.cases_succ,afterLow]
  · change afterHigh w x.2 0 = w 0
    simp [afterHigh,labels,liftBit]

def carries (z : Two q g) (i : Fin (g+1)) :=
  scan (padded (m:=g+1) (follow z)) i false

def original (z : Two q g) (i : Fin (g+1)) :=
  z.1 i - liftBit (carries z i)

def restore (z : Two q g) : Two q g :=
  (original z,fun i => z.2 i - original z i.castSucc)

theorem undo (x : Two q g) : restore (advance x) = x := by
  have he : original (advance x) = x.1 := by
    funext i
    unfold original carries scan
    rw [padded_before _ (by omega) _ (by omega)]
    unfold advance
    rw [read_label]
    simp [afterHigh]
  rw [restore,he]
  refine Prod.ext rfl (funext fun i => ?_)
  simp [advance,afterLow]

end HexagonV2.Arrange
