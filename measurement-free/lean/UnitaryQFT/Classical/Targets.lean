import UnitaryQFT.Classical.Inspect
import UnitaryQFT.Classical.RadPhase
import UnitaryQFT.Classical.WordList

/-! Explicit targets for the search. Wire zero holds the control
when present. The data wires are in increasing order of significance. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix

def plainData (n : ℕ) : TargetData (Word n) n n where
  rows := words n
  input x i := x.val.testBit i.val
  entry := exactQft n

def controlledData (n : ℕ) : TargetData (Bool × Word n) n (1+n) where
  rows := controlledWords n
  input x i :=
    Sum.elim (fun _ : Fin 1 => x.1) (fun j : Fin n => x.2.val.testBit j.val)
      (finSumFinEquiv.symm i)
  entry y x :=
    if y.1 = x.1 then
      if y.1 then exactQft n y.2 x.2
      else if y.2 = x.2 then Scalar.rat 1 else Scalar.rat 0
    else Scalar.rat 0

noncomputable def plainWires (n : ℕ) : Pos (Word n) ≃ Fin n := Equiv.refl _
noncomputable def controlledWires (n : ℕ) : Pos (Bool × Word n) ≃ Fin (1+n) :=
  (Equiv.sumCongr finOneEquiv.symm (Equiv.refl (Fin n))).trans finSumFinEquiv

theorem plain_valid (n : ℕ) : (plainData n).Valid (qft n) (plainWires n) :=
  ⟨words_nodup n, mem_words, fun _ => rfl, exactQft_val n, qft_iso _⟩

theorem controlled_valid (n : ℕ) :
    (controlledData n).Valid (ctrl (qft n)) (controlledWires n) := by
  refine ⟨controlledWords_nodup n, mem_controlledWords, ?_, ?_, ctrl_iso (qft_iso _)⟩
  · intro a
    have hc (x : Bool × Word n) : (controlledData n).input x =
        fun i => atBit x ((controlledWires n).symm i) := by
      funext i
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      cases i <;> simp only [controlledData,controlledWires,Equiv.symm_trans_apply,
        Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] <;> rfl
    funext x i
    rw [TargetData.place, hc]
    rfl
  · intro i j
    cases hi : i.1 <;>
      simp [controlledData, ctrl, branches, hi, apply_ite Scalar.val, Matrix.one_apply]

end UnitaryQFT.Preprocessing
