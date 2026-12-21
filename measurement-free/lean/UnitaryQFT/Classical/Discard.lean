import UnitaryQFT.Classical.Generate
import UnitaryQFT.Quantum.Coherent

/-! Discard the actual auxiliary wires of a numbered gate list. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {a w : ℕ}

/-- The first w coordinates are the input, in the order specified by e.
The last a coordinates are the auxiliary register. -/
def splitWires (e : Pos A ≃ Fin w) (a : ℕ) :
    (Fin (w+a) → Bool) ≃ (A × Word a) where
  toFun x := (Reg.enc.symm fun i => x (finSumFinEquiv (.inl (e i))),
              (bitsEquiv a).symm fun j => x (finSumFinEquiv (.inr j)))
  invFun x i := Sum.elim (fun j => atBit x.1 (e.symm j))
    (bitsEquiv a x.2) (finSumFinEquiv.symm i)
  left_inv x := by
    funext i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i <;> simp [atBit]
  right_inv x := by
    simp [atBit]

omit [Fintype A] in
theorem split_load (e : Pos A ≃ Fin w) (a : ℕ) :
    perm (splitWires e a) * loadWith e a = init A (0 : Word a) := by
  rw [← move_perm, loadWith, move_mul]
  have hh : (fun x => splitWires e a (config e a x)) = fun x => (x,zeros (Word a)) := by
    funext x
    simp [splitWires,config,atBit]
    exact zeros_word a
  rw [hh, ← zero_move, zeroIn, zeros_word]
  rfl

def discardWork (e : Pos A ≃ Fin w) (a : ℕ) :=
  (Process.single (perm (splitWires e a))).seq (readRight A (Word a))

theorem discard_load (e : Pos A ≃ Fin w) (a : ℕ) :
    Discards (loadWith e a) (discardWork e a) := by
  refine ⟨(Process.TP.single (perm_iso _)).seq readRight_tp, ?_⟩
  intro X
  rw [discardWork, Process.seq_act, Process.single_act, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, split_load, Matrix.mul_assoc _ (loadWith e a)ᴴ,
    ← conjTranspose_mul, split_load]
  exact (init_discards (0 : Word a)).undo X

def output (gs : List (Gate (w+a))) (e : Pos A ≃ Fin w) : Process A A :=
  (Process.single (run gs * loadWith e a)).seq (discardWork e a)

structure Meets (gs : List (Gate (w+a))) (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) : Prop where
  joint : ‖run gs * loadWith e a - loadWith e a * V‖ ≤ ε/2
  tp : (output gs e).TP
  diamond : Process.diamond (output gs e) (Process.single V) ≤ ε

theorem Accurate.meets {e : Pos A ≃ Fin w} {V : Sq A} {δ ε : ℝ}
    {gs : List (Gate (w+a))} (h : Accurate gs (loadWith e a) V δ)
    (hv : IsIso V) (he : δ ≤ ε) : Meets gs e V ε := by
  have hj := loadWith_iso e a
  have hd := discard_load e a
  have hu := run_iso gs
  have hc := hd.diamond hj hu hv h.1
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  exact ⟨h.1.trans (by gcongr), (Process.TP.single (hu.mul hj)).seq hd.tp, hc.trans he⟩

end UnitaryQFT.Preprocessing
