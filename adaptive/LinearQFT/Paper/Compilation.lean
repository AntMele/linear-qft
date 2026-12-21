import LinearQFT.Paper.Main
import LinearQFT.Quantum.Preservation
import LinearQFT.Quantum.Composition

/-!
# Section V. Applying the constant-overhead theorem

The adaptive circuit uses at most ε/2 of the error budget. Here we choose
the compiler parameters and prove the final error estimate. The separate
Prove2Me project checks the compiler theorem in its own circuit model.
-/

noncomputable section
namespace LinearQFT
open Control Filter Polynomial Factory Scaling Uniform

/-- Prove2Me tests every density matrix on the input and an arbitrary
finite reference, with the full trace norm. -/
def CloseOnStates {n : ℕ} (H F : Process (Word n) (Word n)) (δ : ℝ) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (X : Sq (Word n × R)), Density X →
    TraceLE ((H.withRef R).act X - (F.withRef R).act X) δ

/-- The compiler acts on all w wires, including the original workspace.
Initializing that workspace and then discarding it cannot increase the error. -/
theorem CloseOnStates.data {n w : ℕ} {H F : Process (Word w) (Word w)} {δ : ℝ}
    (h : CloseOnStates H F δ) {init : Process (Word n) (Word w)}
    {discard : Process (Word w) (Word n)} (hi : init.TP) (hd : discard.TP) :
    CloseOnStates ((init.seq H).seq discard) ((init.seq F).seq discard) δ := by
  intro R _ _ X hX
  simp only [Process.seq_ref, Process.seq_act]
  rw [← Process.act_sub]
  exact (hd.withRef R).contract (h R _ ((hi.withRef R).density hX))

/-- For every fixed accuracy polynomial, choose one linear budget G = g*n
and one positive exponent d. Any implementation within 1/(2 G^d) of the
scheduled channel then approximates the QFT to the requested accuracy. -/
theorem compilation_budget (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ (C : Controller) (g d a : ℕ), 0 < d ∧ ∀ᶠ n : ℕ in atTop,
      let ε := (p.eval (n:ℝ))⁻¹
      let δ := 1 / (2 * ((g*n : ℕ) : ℝ)^d)
      1 ≤ g*n ∧ δ ≤ ε/2 ∧
      ∃ F : Process (Word n) (Word n),
        F.TP ∧ Implements C F (g*n) (a*bits n^2) ∧
        F.DiamondLE (fourierChannel n) (ε/2) ∧
        ∀ H, CloseOnStates H F δ → CloseOnStates H (fourierChannel n) ε := by
  obtain ⟨A,⟨E⟩⟩ := BitCode.construction
  let S := Setup.ofFamily A
  obtain ⟨d,hε⟩ := inverse_polynomial p hd hl
  obtain ⟨C,g,a,_,_,hs⟩ := controller_schedule S E hε
  refine ⟨C,g+1,d+1,a,Nat.succ_pos d,?_⟩
  filter_upwards [hs,hε] with n hs hn
  obtain ⟨hpos,htp,he,hi,_⟩ := hs
  let ε := (p.eval (n:ℝ))⁻¹
  let G := (g+1)*n
  have hnG : n ≤ G := by simp [G,add_mul]
  have hG₀ : 1 ≤ G := Nat.le_trans hpos hnG
  have hG : (1:ℝ) ≤ G := by exact_mod_cast hG₀
  have hδ : 1 / (2 * (G:ℝ)^(d+1)) ≤ ε/2 := by
    have hpow : (n:ℝ)^d ≤ (G:ℝ)^(d+1) :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnG) d).trans
        (pow_le_pow_right₀ hG (Nat.le_succ d))
    have h : 1 ≤ (G:ℝ)^(d+1) * ε :=
      hn.2.2.trans (mul_le_mul_of_nonneg_right hpow hn.1.le)
    have hposG : (0:ℝ) < G := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨hG₀,hδ,channel S d n hpos,htp,?_,he,?_⟩
  · obtain ⟨U,t,hU,ha,hgood,hx,htr,hc,hf,hfit⟩ := hi
    exact ⟨U,t,hU,ha,hgood,hx,htr,hc,hf,fun i =>
      ⟨(hfit i).1,(hfit i).2.trans (Nat.mul_le_mul_right n (Nat.le_succ g))⟩⟩
  · intro H hH R _ _ X hX
    apply ((hH R X hX).triangle (he R X hX.norm)).mono
    change 1 / (2 * (G:ℝ)^(d+1)) + ε/2 ≤ ε
    linarith

end LinearQFT
