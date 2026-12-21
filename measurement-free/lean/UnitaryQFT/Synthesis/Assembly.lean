import UnitaryQFT.Synthesis.Correct

/-! Explicit cost of the assembly for Section IV. The two batch sizes
differ by a factor of two. Both use the same word width. -/
noncomputable section
namespace UnitaryQFT.Dyadic
open Matrix LinearQFT LinearQFT.Circuit Shifts
open scoped Matrix.Norms.L2Operator

variable {p q k l g j a b c K G : ℕ}

private theorem budget (l : ℕ) :
    16 * (1/(2:ℝ)^(l+4)) = 1/2^l := by
  rw [pow_add]
  field_simp
  norm_num

theorem assemble_corrected (hsize : l+4 ≤ q*(2*(k+1))) (even : q/2+q/2 = q)
    (wide : 256 * Nat.clog 2 (2*(q*(2*(k+1)))) ≤ q)
    (hb : ApproxBlock (normalized q k j) g (1/(2:ℝ)^l))
    (hφ : ApproxBlock (products q (2*(k+1))) a (1/(2:ℝ)^(l+4)))
    (ht : Correction.Tests (residual q (2*(k+1))) c (l+4))
    (hg : g+2*a+114*(q*(2*(k+1)))+2+3*c ≤ G*(q*(2*(k+1)))) :
    Realization q k j G l := by
  obtain ⟨A,hA,herr⟩ := hb
  have ha : ApproxBlock A g 0 := ⟨A,hA,by simp⟩
  have hs := Correction.implement hA.contract ht (local_products even ha hφ)
  obtain ⟨_,⟨w,hw,S,hS,rfl⟩,he⟩ := hs
  obtain ⟨u,_,U,hU,rfl⟩ := hA
  refine ⟨u,w,U,S,hU.iso,by omega,hS.mono (by omega) (by omega),herr,?_⟩
  have htay := Taylor.averaged_error even (by omega) wide hU.iso 0
  have hsmall : 1/(2:ℝ)^(q*(2*(k+1))) ≤ 1/2^(l+4) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hsize)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add he ((norm_sub_rev _ _).le.trans htay)).trans ?_)
  linarith [budget l, show 0 < 1/(2:ℝ)^(l+4) by positivity]

/-- At these word widths the gates and workspace needed outside the
subroutines fit in a common linear budget, including scalar precision. -/
theorem assemble_cost (hp : 16 ≤ p) (hsize : l+4 ≤ 2^p)
    (hw : ApproxBlock (WordLayers.transforms (wordWidth p) (pairIndex p))
      (G*2^p) (1/(2:ℝ)^(l+4)))
    (hb : ApproxBlock (products (wordWidth p) (pairIndex p+1))
      (G*2^p) (1/(2:ℝ)^(l+4)))
    (hφ : ApproxBlock (products (wordWidth p) (2*(pairIndex p+1)))
      (G*2^p) (1/(2:ℝ)^(l+4)))
    (ht : Correction.Tests (residual (wordWidth p) (2*(pairIndex p+1)))
      (G*2^p) (l+4)) :
    Realization (wordWidth p) (pairIndex p) (cutoff p) (13*G+2600) l := by
  have h := normalize_cost hp (l+4) (WordLayers.cost (word_even p) hw hb)
  have he : 1/(2:ℝ)^(l+4)+(6*(1/2^(l+4))+2*(1/2^(l+4))) ≤ 1/2^l := by
    linarith [budget l, show 0 < 1/(2:ℝ)^(l+4) by positivity]
  refine assemble_corrected ?_ (word_even p) ?_ (h.mono le_rfl he) hφ ht ?_
  · simpa only [pack_size hp] using hsize
  · rw [pack_size hp]
    exact (word_range p).1
  · rw [pack_size hp]
    have := room hp
    rw [add_mul, mul_assoc]
    omega

def WordTransforms (K G : ℕ) : Prop :=
  ∀ p l : ℕ, 16 ≤ p → K*(l+1) ≤ 2^p →
    ApproxBlock (WordLayers.transforms (wordWidth p) (pairIndex p)) (G*2^p) (1/(2:ℝ)^l)

def PhaseBatches (K G : ℕ) : Prop :=
  ∀ p l : ℕ, 16 ≤ p → K*(l+1) ≤ 2^p → ∀ r : ℕ, r ≤ 2*(pairIndex p+1) →
    ApproxBlock (products (wordWidth p) r) (G*2^p) (1/(2:ℝ)^l)

def ResidualTests (K G : ℕ) : Prop :=
  ∀ p l : ℕ, 16 ≤ p → K*(l+1) ≤ 2^p →
    Correction.Tests (residual (wordWidth p) (2*(pairIndex p+1))) (G*2^p) l

theorem finite_of_parts (hw : WordTransforms K G) (hb : PhaseBatches K G)
    (ht : ResidualTests K G) :
    FiniteImplementation (5*(K+1)) (13*G+2600) := by
  intro p l hp hl
  have hs : K*(l+4+1) ≤ 2^p := by nlinarith
  exact assemble_cost hp (by nlinarith) (hw p _ hp hs) (hb p _ hp hs _ (by omega))
    (hb p _ hp hs _ le_rfl) (ht p _ hp hs)

theorem upper_of_parts (hw : WordTransforms K G) (hb : PhaseBatches K G)
    (ht : ResidualTests K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (C * (n + precision ε)) (C * (precision ε + Nat.clog 2 (2*n))) :=
  finite_upper (finite_of_parts hw hb ht)

theorem exponential_of_parts (hw : WordTransforms K G) (hb : PhaseBatches K G)
    (ht : ResidualTests K G) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (C*n) (C*n) :=
  finite_exponential (finite_of_parts hw hb ht)

end UnitaryQFT.Dyadic
