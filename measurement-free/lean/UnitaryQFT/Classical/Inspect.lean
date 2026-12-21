import UnitaryQFT.Classical.Physical
import UnitaryQFT.Classical.GateUnitary
import UnitaryQFT.Classical.ScalarSeed
import UnitaryQFT.Classical.NormCheck
import UnitaryQFT.Classical.Enumerate

/-! Compare a numbered gate list to a target with exact entries. The test
uses all input columns and retains all work wires in the output. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix
open scoped Matrix.Norms.L2Operator

variable {A : Type} {n w a m : ℕ}

structure TargetData (A : Type) (n w : ℕ) where
  rows : List A
  input : A → Fin w → Bool
  entry : A → A → Scalar (n+1)

namespace TargetData

variable (D : TargetData A n w)

def place (a : ℕ) (x : A) (i : Fin (w+a)) : Bool :=
  Sum.elim (D.input x) (fun _ => false) (finSumFinEquiv.symm i)

def residual (gs : List (Gate (w+a))) (z : Fin (w+a) → Bool) (x : A) :
    Scalar (n+1) :=
  Scalar.sub (exactRun (Nat.succ_pos n) gs z (D.place a x))
    (ExactGram.sum (fun y =>
      if Seed.same z (D.place a y) then D.entry y x else Scalar.rat 0) D.rows)

def accept (m : ℕ) (gs : List (Gate (w+a))) : Bool :=
  test D.rows (configs (w+a)) (D.residual gs) (1/2^(m+2))

def candidate (m g a : ℕ) : List (Gate (w+a)) :=
  Search.find (w+a) g (D.accept m)

variable [Reg A] [Fintype A] [DecidableEq A] {V : Sq A} {e : Pos A ≃ Fin w}

structure Valid (V : Sq A) (e : Pos A ≃ Fin w) : Prop where
  nodup : D.rows.Nodup
  complete : ∀ i, i ∈ D.rows
  load : ∀ a, D.place a = config e a
  correct : ∀ i j, (D.entry i j).val = V i j
  iso : IsIso V

variable {D}

theorem Valid.matrix (h : D.Valid V e) (gs : List (Gate (w+a))) :
    Matrix.of (fun z x => (D.residual gs z x).val) =
      run gs * loadWith e a - loadWith e a * V := by
  ext z x
  rw [Matrix.of_apply, residual, Scalar.val_sub, exactRun_val, ExactGram.val_sum _ _ h.nodup,
    ExactGram.full h.complete, h.load, Matrix.sub_apply, loadWith, move_col, Matrix.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Seed.same_iff, move, apply_ite Scalar.val, h.correct, ite_mul]

theorem Valid.accept_iff (h : D.Valid V e) (gs : List (Gate (w+a))) :
    D.accept m gs = true ↔
      normTest (run gs * loadWith e a - loadWith e a * V) (1/2^(m+2)) := by
  rw [accept, test_iff h.nodup h.complete (configs_nodup _) mem_configs, h.matrix]
  norm_num

theorem Valid.sound (h : D.Valid V e) (gs : List (Gate (w+a)))
    (ha : D.accept m gs = true) : Accurate gs (loadWith e a) V (1/(2:ℝ)^m) := by
  have hb := normTest_sound (by positivity) ((h.accept_iff _).mp ha)
  have hc : ‖run gs * loadWith e a - loadWith e a * V‖ ≤ 1/(2:ℝ)^m/2 := by
    refine hb.trans ?_
    rw [pow_add]
    field_simp
    norm_num
  have hi := (run_iso gs).mul (loadWith_iso e a)
  have hj := (loadWith_iso e a).mul h.iso
  refine ⟨hc, (Process.diamond_le (Process.TP.single hi) (Process.TP.single hj) _).mpr ?_⟩
  have hn := (operator_error_iff _ _ (by positivity)).mpr hc
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    Process.DiamondLE.unitaries hi hj hn (by positivity)

theorem Valid.complete_search (h : D.Valid V e) {g : ℕ}
    (hi : Implements V (1/(2:ℝ)^(m+1)) g a) :
    (D.candidate m g a).length ≤ g ∧ D.accept m (D.candidate m g a) = true := by
  obtain ⟨gs,hl,ho,_⟩ := realize_list hi h.iso (by positivity) e
  apply Search.find_spec
  refine ⟨gs,hl,(h.accept_iff _).mpr (normTest_complete ?_)⟩
  rw [show m + 2 = m + 1 + 1 from rfl, pow_succ _ (m+1), ← div_div]
  exact ho

end TargetData
end UnitaryQFT.Preprocessing
