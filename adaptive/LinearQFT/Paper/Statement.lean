import LinearQFT.Paper.Main
import LinearQFT.Bounds.Probability
import LinearQFT.Quantum.Diamond

/-!
Theorem I.1 using the supremum definition of diamond distance.
The upper and lower bounds on the displayed implementation refer to the same physical traces.
-/

noncomputable section
namespace LinearQFT
open Control Assembly Filter Polynomial Factory Scaling Uniform

private theorem worst_branch {n q : ℕ} {F : Process (Word n) (Word n)}
    {t : F.Outcome → Tape} {S : Set Wire} (h : Exec S S (word data n) (word data n) F t)
    (hu : ∀ i, (t i).length ≤ q) (hf : F.TP) {ε : ℝ} (he : F.DiamondLE (fourierChannel n) ε)
    (hε : ε < 1) :
    (∀ i, Physical.count (t i) ≤ q) ∧
    ∃ i, 0 < F.probability (pureState (basis 0)) i ∧ n ≤ 2*Physical.count (t i) :=
  ⟨fun j => (Physical.count_le _).trans (hu j),Physical.positive_branch h hf he hε⟩

/-- All constants and the finite classical program are chosen before the input width.
The adaptive circuit uses at most half the error budget in Section V. -/
theorem paper_statement (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    ∃ (C : Controller) (G A T B : ℕ), ∀ᶠ n : ℕ in atTop,
      let ε := (p.eval (n:ℝ))⁻¹
      C.time n ≤ T*n*bits n ∧ C.WorksIn n (B*bits n^2) ∧
      (∃ (F : Process (Word n) (Word n)) (S : Set Wire) (t : F.Outcome → Tape),
        F.Channel ∧ F.diamond (fourierChannel n) ≤ ε / 2 ∧
        S.Finite ∧ S.ncard ≤ A*bits n^2 ∧ Good S (word data n) ∧
        Exec S S (word data n) (word data n) F t ∧
        C.traces n = traceOf t ∧ Causal (C.traces n) ∧
        (∀ w, ∃! i, Follows w (t i)) ∧
        (∀ i, Fits (S ∪ Set.range (word data n)) (t i)) ∧
        (∀ i, Physical.count (t i) ≤ G*n) ∧
        (∃ i, 0 < F.probability (pureState (basis 0)) i ∧ n ≤ 2*Physical.count (t i))) ∧
      ∀ (F : Process (Word n) (Word n)) (q : ℕ),
        F.Channel → F.diamond (fourierChannel n) ≤ ε →
        (∀ (S R : Set Wire) (t : F.Outcome → Tape),
          Exec S R (word data n) (word data n) F t → (∀ i, Physical.count (t i) ≤ q) →
          n ≤ 2*q) ∧ (Locality.RunsIn F q → n ≤ 2*q) := by
  obtain ⟨A₀,⟨E⟩⟩ := BitCode.construction
  let S := Setup.ofFamily A₀
  have hlow := lower_bound (inverse_polynomial p hd hl)
  obtain ⟨d,hε⟩ := inverse_polynomial p hd hl
  obtain ⟨C,G,A,T,B,hu⟩ := controller_schedule S E hε
  refine ⟨C,G,A,T,B,?_⟩
  filter_upwards [hu,hlow,hε] with n h hn hε'
  obtain ⟨hn',hF,he,⟨U,t,hs,ha,hx,hf,hc,hca,hfollows,hfit⟩,ht,hb⟩ := h
  have hg := worst_branch hf (fun i => (hfit i).2) hF he (by linarith [hε'.2.1])
  refine ⟨ht,hb,⟨channel S d n hn',U,t,hF.channel,(Process.diamond_le hF (fourier_tp n) _).mpr he,
      hs,ha,hx,hf,hc,hca,hfollows,fun i => (hfit i).1,hg.1,hg.2⟩,
    fun X q hx hX => hn X q ((Process.diamond_le hx.tp (fourier_tp n) _).mp hX)⟩

end LinearQFT
