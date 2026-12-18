import LinearQFT.Control.Complete
import LinearQFT.Workspace.Controller
import LinearQFT.Bounds.Physical
import LinearQFT.BitCode.Explicit

/-!
# Theorem I.1. Optimal approximate QFT

The controller, the physical circuit, the error bound and the resource
accounting below all refer to the same channel. BitCode.construction
supplies the graph and both finite machines required in Appendix C.
-/

noncomputable section
namespace LinearQFT
open Control Assembly Circuit Filter Factory Scaling Uniform Polynomial

/-- An implementation on the original n data wires. The pool U consists
of auxiliary qubits. The real instruction tape contains every reset,
measurement and random bit as well as every coherent gate. -/
def Implements (C : Controller) {n : ℕ} (F : Process (Word n) (Word n))
    (operations auxiliary : ℕ) : Prop :=
  ∃ (U : Set Wire) (t : F.Outcome → Tape),
    U.Finite ∧ U.ncard ≤ auxiliary ∧ Good U (word data n) ∧
    Exec U U (word data n) (word data n) F t ∧
    C.traces n = traceOf t ∧ Causal (C.traces n) ∧
    (∀ w, ∃! i, Follows w (t i)) ∧
    (∀ i, Fits (U ∪ Set.range (word data n)) (t i) ∧ (t i).length ≤ operations)

/-- The upper bound with a single finite program for all input widths.
We use the full, unhalved diamond norm. -/
def AdaptiveUpper (ε : ℕ → ℝ) :=
  ∃ (C : Controller) (G A T B : ℕ), ∀ᶠ n in atTop,
    ∃ F : Process (Word n) (Word n),
      F.TP ∧ F.DiamondLE (fourierChannel n) (ε n) ∧
      Implements C F (G*n) (A*bits n^2) ∧
      C.time n ≤ T*n*bits n ∧ C.WorksIn n (B*bits n^2)

/-- The same lower bound holds directly for addressed circuits and
for the relaxed local-history model. In the first formulation coin
tosses are free. The second permits arbitrary workspace operations. -/
def AdaptiveLower (ε : ℕ → ℝ) :=
  ∀ᶠ n in atTop, ∀ (F : Process (Word n) (Word n)) (q : ℕ),
    F.DiamondLE (fourierChannel n) (ε n) →
    (∀ (S T : Set Wire) (t : F.Outcome → Tape),
      Exec S T (word data n) (word data n) F t → (∀ i, Physical.count (t i) ≤ q) → n ≤ 2*q) ∧
    (Locality.RunsIn F q → n ≤ 2*q)

theorem implements_schedule (S : Setup) (E : Decoder.Explicit S.family)
    (d n : ℕ) (hn : 0 < n) (h2 : bits n^2 ≤ n) (h3 : bits n^3 ≤ n)
    (C : Controller) (hc : C.traces n = instructions S E d n hn) :
    Implements C (channel S d n hn) (recordFactor S d*n) (spaceFactor S d*bits n^2) := by
  obtain ⟨hu,ha,t,ht,hb⟩ := encoded_schedule S E d hn h2 h3
  have he := no_extra_branches C n ht (fun i => hc.symm ▸ (hb i).1)
  exact ⟨_,t,hu,ha,data_free _ _ _,ht,he.1,C.script.causal _,he.2,
    fun i => ⟨(hb i).2.1,(hb i).2.2.1.length⟩⟩

/-- Keep the actual channel in the statement so that the compiler can
be applied to the very same schedule and graph as the controller. -/
theorem controller_schedule (S : Setup) (E : Decoder.Explicit S.family) {d : ℕ}
    {ε : ℕ → ℝ} (hd : ∀ᶠ n in atTop, Accuracy n d (ε n)) :
    ∃ (C : Controller) (G A T B : ℕ), ∀ᶠ n in atTop, ∃ hn : 0 < n,
      let F := channel S d n hn
      F.TP ∧ F.DiamondLE (fourierChannel n) (ε n / 2) ∧
      Implements C F (G*n) (A*bits n^2) ∧
      C.time n ≤ T*n*bits n ∧ C.WorksIn n (B*bits n^2) := by
  obtain ⟨C,a,b,c,header,hc⟩ := generate S E d
  obtain ⟨B,hB⟩ := C.bounded a (Header.workFactor S E (factor S d))
  refine ⟨C,recordFactor S d,spaceFactor S d,c,B,?_⟩
  filter_upwards [hd, eventually_gt_atTop 0, bits_pow_eventually 2, bits_pow_eventually 3,
    bits_pow_eventually (E.polyDegree+1),graph_exponent E.polyDegree] with n h hn h2 h3 hp hg
  obtain ⟨ht,hw,_,htime⟩ := hc n hn h2 h3 hp
  have hspace := hB n (header.symm ▸ Plan.input_fits S E d hn h2)
    (header.symm ▸ Header.graph_storage S E d hn hg) hw
  obtain ⟨htp,herr,_⟩ := integer_bounds S E h hn h2 h3 hp
  exact ⟨hn,htp,herr,implements_schedule S E d n hn h2 h3 C ht,htime,hspace⟩

theorem upper_bound {A : Decoder.Family} (E : Decoder.Explicit A)
    {ε : ℕ → ℝ} (he : PolynomialRegime ε) : AdaptiveUpper ε := by
  obtain ⟨d,hd⟩ := he
  let S := Setup.ofFamily A
  obtain ⟨C,G,A',T,B,hc⟩ := controller_schedule S E hd
  refine ⟨C,G,A',T,B,?_⟩
  filter_upwards [hd,hc] with n he hn
  obtain ⟨hn,hf,herr,h⟩ := hn
  exact ⟨channel S d n hn,hf,herr.mono (half_le_self he.1.le),h⟩

theorem lower_bound {ε : ℕ → ℝ} (he : PolynomialRegime ε) : AdaptiveLower ε := by
  obtain ⟨d,hd⟩ := he
  filter_upwards [hd] with n h
  exact fun _ _ ha => ⟨fun _ _ _ hF hc => Physical.lower hF hc ha h.2.1,
    fun hr => adaptive_lower_bound hr ha h.2.1⟩

theorem optimal_regime {ε : ℕ → ℝ} (he : PolynomialRegime ε) :
    AdaptiveUpper ε ∧ AdaptiveLower ε := by
  obtain ⟨A,⟨E⟩⟩ := BitCode.construction
  exact ⟨upper_bound E he,lower_bound he⟩

/-- Theorem I.1 for the reciprocal of any fixed real polynomial of
positive degree with positive leading coefficient. The slightly weaker
nonnegativity premise suffices since the degree is positive. -/
theorem optimal_approximate_qft
    (p : ℝ[X]) (hd : 0 < p.degree) (hl : 0 ≤ p.leadingCoeff) :
    let ε := fun n : ℕ => (p.eval (n:ℝ))⁻¹
    AdaptiveUpper ε ∧ AdaptiveLower ε :=
  optimal_regime (inverse_polynomial p hd hl)

end LinearQFT
