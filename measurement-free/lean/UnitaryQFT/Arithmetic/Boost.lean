import UnitaryQFT.Arithmetic.Correlation
import UnitaryQFT.Synthesis.DirectCost

/-! Initializing the iteration on a short register and extending it
to a wider register. We keep the scalar error separate from the
input-dependent error. Only the latter needs exponential precision. -/
noncomputable section
namespace UnitaryQFT.Arithmetic
open Matrix LinearQFT LinearQFT.Circuit Finset Encoding Shifts
open scoped Matrix.Norms.L2Operator ComplexConjugate Real

variable {m n g : ℕ}

def Gradient (n g : ℕ) (e b : ℝ) :=
  ∃ (f : Word n → ℂ) (z : ℂ), Compiles (diagonal f) g ∧ ‖z‖ ≤ 1 ∧
    ‖z - 1‖ ≤ b ∧ ∀ x, ‖f x - χ x * z‖ ≤ e

theorem Gradient.mono {g' : ℕ} {e b e' b' : ℝ} (h : Gradient n g e b)
    (hg : g ≤ g') (he : e ≤ e') (hb : b ≤ b') : Gradient n g' e' b' := by
  obtain ⟨f,z,hf,hz,hs,ha⟩ := h
  exact ⟨f,z,hf.mono hg,hz,hs.trans hb,fun x => (ha x).trans he⟩

private theorem entry {A : Type} [DecidableEq A] [Fintype A] {X Y : Sq A}
    {d : ℝ} (h : Near X Y d) (i : A) : ‖X i i - Y i i‖ ≤ d := by
  have he := h (basis i)
  rw [mul_basis,len_basis,mul_one] at he
  refine le_trans ?_ he
  apply le_of_sq_le_sq _ (len_nonneg _)
  rw [len_sq]
  exact single_le_sum (f:=fun j => ‖(X-Y) j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem initial (hn : 1 ≤ n) : Gradient n (15000006*n*n) (1/(2:ℝ)^n) 0 := by
  obtain ⟨U,hu,h⟩ := (FiniteWidth.phases n).block hn le_rfl
  let p (x : Word n) : Shift n := (x,1)
  have hp : Projection p := projPair (Projection.self _) (Projection.const _)
  refine ⟨fun x => U (p x) (p x), 1,(pull_compiles hp hu).mono ?_,by simp,by simp,?_⟩
  · simp only [Shift,width_prod,width_word]
    nlinarith
  · intro x
    have hh := entry ((operator_error_iff _ _ (by positivity)).mpr h) (p x)
    simpa [p,phasePair,Twirl.full_phase] using hh

private theorem bounded {f : Word n → ℂ} (h : Compiles (diagonal f) g) (i : Word n) :
    ‖f i‖ ≤ 1 := by simpa using Product.entry_le h i

theorem Gradient.boost {e b : ℝ} (h : Gradient n g e b) (hn : n ≤ m)
    (hd : 8 / (2:ℝ)^n ≤ e) :
    Gradient m (2*g + 400*(m+1)) (8*e^2) (2*(2*e+b)) := by
  obtain ⟨f,z,hf,hz,hs,ha⟩ := h
  let F (i : Word m) := f (high n i)
  have he (i) : ‖F i - χ i * z‖ ≤ 2*e := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (χ (high n i) * z) _).trans ?_
    rw [← sub_mul,norm_mul,two_mul]
    exact add_le_add (ha _) ((mul_le_of_le_one_right (norm_nonneg _) hz).trans
      ((high_error hn i).trans hd))
  have hc := corr_circuit hn hf
  refine ⟨corr F,corr F 0,hc,bounded hc 0,corr_scalar (fun i => bounded hf _) ?_,?_⟩
  · intro i
    refine (norm_sub_le_norm_sub_add_norm_sub _ (χ i * z) _).trans (add_le_add (he _) ?_)
    rw [← mul_sub_one,norm_mul,norm_χ,one_mul]
    exact hs
  · intro i
    exact (corr_error he i).trans (by ring_nf; exact le_rfl)

end UnitaryQFT.Arithmetic
