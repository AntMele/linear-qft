import UnitaryQFT.Classical.GateList
import UnitaryQFT.Classical.InverseList
import UnitaryQFT.Paper.Linear

/-! Give the two transforms from Theorem I.1 on explicitly numbered
wires. The gate format has fixed width and the reader recovers the
same circuit. We compare the output on all wires before discarding
any auxiliary qubits. -/
noncomputable section
namespace UnitaryQFT.Preprocessing
open LinearQFT LinearQFT.Circuit Matrix Assembly
open scoped Matrix.Norms.L2Operator

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg B] [Fintype B] [DecidableEq B] {n a g w : ℕ} {V : Sq A} {ε : ℝ}

def Accurate (l : List (Gate n)) (J : Op A (Fin n → Bool)) (V : Sq A) (ε : ℝ) :=
  ‖run l * J - J * V‖ ≤ ε/2 ∧
  Process.diamond (Process.single (run l * J)) (Process.single (J * V)) ≤ ε

private theorem realize {W : Sq (A × B)} {s : ℕ}
    (hu : Alphabet W g s) (hV : IsIso V) (he : 0 < ε)
    (hj : ‖W * zeroIn A B - zeroIn A B * V‖ ≤ ε/2)
    (ha : s + width B ≤ a) (p : Layout A n a)
    {x : A → Fin n → Bool} (hx : Holds p x) :
    ∃ l : List (Gate n), l.length ≤ g ∧ Accurate l (move x) V ε := by
  let q := p.take ha
  have hq : Holds q x := hx.take ha
  let J := move (extendData q x)
  obtain ⟨l,hl,h⟩ := compile hu q.extend
  have hm : J * zeroIn A B = move x := by
    unfold J
    rw [zero_move,move_mul]
    exact congrArg move (funext hq.reset)
  have hc : run l * move x = J * (W * zeroIn A B) := by
    rw [←hm,←Matrix.mul_assoc,←Matrix.mul_assoc]
    exact congrArg (· * zeroIn A B) (h _ hq.extend)
  have hi : IsIso J := hq.extend.move_iso
  have hn : Near (run l * move x) (move x * V) (ε/2) := by
    have h' := post hi ((operator_error_iff _ _ (by positivity)).mpr hj)
    rw [←Matrix.mul_assoc J (zeroIn A B),hm] at h'
    rw [hc]
    exact h'
  have hu' : IsIso (run l * move x) := by
    rw [hc]
    exact hi.mul (hu.discrete.iso.mul (append_iso (len_basis _)))
  have hv := hx.move_iso.mul hV
  refine ⟨l,hl,(operator_error_iff _ _ (by positivity)).mp hn,?_⟩
  apply (Process.diamond_le (Process.TP.single hu') (Process.TP.single hv) _).mpr
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using
    Process.DiamondLE.unitaries hu' hv hn (by positivity)

theorem realize_list (h : Implements V ε g a) (hv : IsIso V) (he : 0 < ε)
    (e : Pos A ≃ Fin w) :
    ∃ l : List (Gate (w+a)), l.length ≤ g ∧ Accurate l (loadWith e a) V ε := by
  obtain ⟨P,u,s,W,ha,hu,hj,_⟩ := h
  apply realize hu hv he _ _ (initial e a) (initial_holds e a)
  · simpa only [zeroIn,zeros_prod,zeros_word,init] using hj
  · rw [width_prod,width_word,width_word]
    omega

end UnitaryQFT.Preprocessing
