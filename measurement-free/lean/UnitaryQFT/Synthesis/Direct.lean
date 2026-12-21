import UnitaryQFT.Synthesis.FullTwirl
import UnitaryQFT.Synthesis.ShortBounds

/-! A direct nonuniform reduction to the two subword lemmas in
Appendices G and I. The hypotheses here use the physical gate
alphabet and the initialized-register convention of the paper. -/
noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Circuit Twirl Shifts
open scoped Matrix.Norms.L2Operator

theorem Alphabet.gates_three {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {U : Sq A} {g a : ℕ} (h : Alphabet U g a) : Gates 3 U g a := by
  induction h with
  | skip => exact .skip
  | had => exact .H
  | piOverFour => exact .phase (1 : Word 3) le_rfl
  | cnot => exact .cnot
  | mul _ _ i j => exact .mul i j
  | left _ _ i => exact i.left _
  | view _ he i => exact i.view he
  | clean _ he i => exact i.clean he
  | mono _ hg ha i => exact i.mono hg ha

/-- Gate and error conclusion of Appendix G at exponent one. -/
def ProductPhaseBound (g : ℕ) :=
  ∀ s : ℕ, 1 ≤ s → ∃ w ≤ g*s, ∃ U : Sq (Shift s × Word w),
    Alphabet U (g*s) (g*s) ∧
    let J := init (Shift s) (0 : Word w)
    ‖U * J - J * phasePair (full s)‖ ≤ 1 / (2:ℝ)^s

/-- A single overlap circuit needs product phases only up to width N. -/
def LocalPhaseBound (N g : ℕ) :=
  ∀ s : ℕ, 1 ≤ s → s ≤ N → ∃ w ≤ g*s, ∃ U : Sq (Shift s × Word w),
    Alphabet U (g*s) (g*s) ∧
    let J := init (Shift s) (0 : Word w)
    ‖U * J - J * phasePair (full s)‖ ≤ 1 / (2:ℝ)^s

/-- The constant-overlap conclusion of Appendix I. -/
def FourierOverlapBound (N g : ℕ) :=
  ∀ d : ℕ, (∃ h : ℕ, d = 2^h) → N ≤ d →
    ∃ w ≤ g*d, ∃ U : Sq (Word d × Word w), Alphabet U (g*d) (g*d) ∧
      9/10 ≤ ‖overlap (zeroBlock (init (Word d) (0 : Word w)) U)‖

variable {N G g : ℕ}

theorem ProductPhaseBound.localize (h : ProductPhaseBound g) (N : ℕ) :
    LocalPhaseBound N g := fun s hs _ => h s hs

theorem LocalPhaseBound.block {s : ℕ} (h : LocalPhaseBound N g) (hs : 1 ≤ s) (hle : s ≤ N) :
    ApproxBlock (phasePair (full s)) (g*s) (1 / (2:ℝ)^s) := by
  obtain ⟨w,hw,U,hU,he⟩ := h s hs hle
  let J := init (Shift s) (0 : Word w)
  have hj : IsIso J := init_iso _
  refine ⟨_,⟨w,hw,U,hU.gates_three,rfl⟩,?_⟩
  have eq : zeroBlock J U - phasePair (full s) = Jᴴ * (U*J-J*phasePair (full s)) := by
    rw [zeroBlock,Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,hj.gram,one_mul]
  rw [eq]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_left (norm_nonneg _) (iso_op_le hj)).trans he

theorem ProductPhaseBound.block (h : ProductPhaseBound g) (s : ℕ) (hs : 1 ≤ s) :
    ApproxBlock (phasePair (full s)) (g*s) (1 / (2:ℝ)^s) :=
  (h.localize s).block hs le_rfl

theorem FourierOverlapBound.cores (h : FourierOverlapBound N G) :
    Dyadic.Cores (2^N) G := by
  intro p _ hp
  have hn := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  have hr := (Dyadic.word_range p).1
  rw [← pow_succ',Nat.clog_pow _ _ (by decide)] at hr
  obtain ⟨w,hw,U,hU,he⟩ := h (Dyadic.wordWidth p) ⟨_,rfl⟩ (by omega)
  exact ⟨_,⟨w,hw,U,hU.gates_three,rfl⟩,(by norm_num : (1:ℝ)/2 ≤ 9/10).trans he⟩

/-- This implication does not bound the time to generate the gate list. -/
theorem circuit_bounds_of_subwords (hp : ProductPhaseBound g) (hc : FourierOverlapBound N G) :
    CircuitBounds :=
  bounds_of_short (Dyadic.short_from_phases hc.cores hp.block) (by positivity)

end UnitaryQFT
