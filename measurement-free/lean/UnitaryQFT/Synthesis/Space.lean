import UnitaryQFT.Synthesis.FullTransform
import UnitaryQFT.Paper.Statement

/-! The workspace bound in Theorem I.1, with a larger gate count.
A single gradient register is reused inside the short circuit. All
calls in the overlapping construction use the same work qubits. -/
noncomputable section
namespace UnitaryQFT.FiniteWidth
open LinearQFT LinearQFT.Circuit LinearQFT.Blocks
open scoped Matrix.Norms.L2Operator

variable {n m P w g a : ℕ} {ε : ℝ}

/-- Count the controlled implementation with the same work registers
and one additional clean qubit. -/
private theorem pair {W : Sq (Word n × (Word P × Word w))}
    (h : Gates 3 W g a) (hd : 0 ≤ ε/2)
    (hj : Near (W * init (Word n) ((0 : Word P),(0 : Word w)))
      (init (Word n) ((0 : Word P),(0 : Word w)) * qft n) (ε/2)) :
    Both n ε (360*g) (P+w+a+1) := by
  constructor
  · exact ⟨P,w,a,W,by omega,(Alphabet.of_gates h).mono (by omega) le_rfl,
      (operator_error_iff _ _ hd).mp hj,
      (Process.TP.single (h.iso.mul (init_iso _))).seq readRight_tp,
      (joint_diamond h.iso (qft_iso _) hd hj).trans (by linarith)⟩
  · have hc : Gates 3 (ctrlWork W) (40*g) (a+1) :=
      (ctrl_cost h).view (Wiring.assoc _ _ _)
    have he := ctrl_joint hd hj
    exact ⟨P,w,a+1,_,by omega,(Alphabet.of_gates hc).mono (by omega) le_rfl,
      (operator_error_iff _ _ hd).mp he,
      (Process.TP.single (hc.iso.mul (init_iso _))).seq readRight_tp,
      (joint_diamond hc.iso (ctrl_iso (qft_iso _)) hd he).trans (by linarith)⟩

/-- The factor b in the gate count comes from the quadratic cost of
a short transform. It does not enter the number of work qubits a
second time. -/
theorem space_at (hn : 0 < n) (hm : 1/(2:ℝ)^m ≤ ε) :
    Both n ε (6000000000000*bits n m*(n+m)) (2100*bits n m) := by
  let b := bits n m + 4
  let G := 15000000*(2*b)
  have hbit := (bit_range hn m).1
  have hb : b ≤ 2*(5*1)*bits n m := by unfold b; omega
  have hP : 2*b ≤ 10*bits n m := by unfold b; omega
  obtain ⟨w,hw,U,hU,hu⟩ := Readout.full_transform (p:=2*b) (by unfold b; omega)
  obtain ⟨L,⟨s⟩⟩ := layout_exists (b:=b) (by unfold b; omega) hn
  have he : 1/(2:ℝ)^(2*b) ≤ tolerance n m :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by unfold b; omega))
  have hr : Realized (qft (2*b)) (0 : Word w) (G*(2*b)) (100*(2*b)) (tolerance n m) :=
    ⟨U,hU,hu.mono he⟩
  obtain ⟨W,hW,he'⟩ := assemble s (tolerance_pos _ _).le hr
  have hg := (resources (G:=G) s hb (hw.trans
    (Nat.mul_le_mul_right _ (by unfold G b;omega : 100 ≤ G)))).2
  have hc : Gates 3 W (gateFactor 1 G*(n+m)) (100*(2*b)) :=
    hW.gates.mono (by simpa only [width_prod,width_word] using hg) le_rfl
  have hd : 0 ≤ ε/2 := by have : 0 < ε := lt_of_lt_of_le (by positivity) hm; positivity
  obtain ⟨ha,hc'⟩ := pair hc hd (he'.mono (error_budget s le_rfl hm))
  have hg' : 360*(gateFactor 1 G*(n+m)) ≤ 6000000000000*bits n m*(n+m) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by unfold gateFactor G;omega)
  have hs : 2*b+w+100*(2*b)+1 ≤ 2100*bits n m := by omega
  exact ⟨ha.mono hg' hs,hc'.mono hg' hs⟩

theorem space_upper (hn : 0 < n) (hε : 0 < ε) :
    let b := precision ε + Nat.clog 2 (2*n)
    Both n ε (6000000000000*b*(n+precision ε)) (2100*b) :=
  space_at hn (precision_spec hε)

theorem space_exponential (hn : 0 < n) :
    Both n (1/(2:ℝ)^n) (24000000000000*n^2) (4200*n) := by
  obtain ⟨ha,hb⟩ := space_at (m:=n) hn le_rfl
  have hs := (bit_range hn n).2
  have hg : 6000000000000*bits n n*(n+n) ≤ 24000000000000*n^2 := by
    refine (Nat.mul_le_mul_right (n+n) (Nat.mul_le_mul_left _ hs)).trans_eq ?_
    ring
  exact ⟨ha.mono hg (by omega),hb.mono hg (by omega)⟩

end UnitaryQFT.FiniteWidth
