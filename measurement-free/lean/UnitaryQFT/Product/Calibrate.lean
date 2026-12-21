import UnitaryQFT.Synthesis.Direct

/-! Reducing Appendix G to a statement about diagonal entries.
The input width may be increased by a constant factor. The provisional
circuit can have arbitrary off-diagonal entries and an unknown scalar
of modulus at least one half. -/
noncomputable section
namespace UnitaryQFT.Product
open LinearQFT LinearQFT.Circuit Matrix Shifts Twirl
open scoped Matrix.Norms.L2Operator

variable {s n k g l : ℕ}

def embed (s n : ℕ) (x : Shift s) : Shift n :=
  (scaled n s x.1.val, (x.2.val : Word n))

theorem embed_projection (s n : ℕ) : Projection (embed s n) := by
  rintro (i|i)
  · exact ((Projection.scaledWord s n s).comp Projection.fst) i
  · exact ((Projection.widen s n).comp Projection.snd) i

theorem embed_phase (h : s ≤ n) (x : Shift s) :
    χ ((embed s n x).1 * (embed s n x).2) = χ (x.1*x.2) := by
  simpa only [embed,ZMod.natCast_zmod_val] using χ_scaled_mul h x.1.val x.2.val

/-- Only the surviving amplitudes on computational-basis inputs enter
this criterion. There is no assumption on the auxiliary output states. -/
def Raw (k g : ℕ) : Prop :=
  ∀ n l : ℕ, k*(l+1) ≤ n → 1 ≤ n → ∃ z : ℂ, 1/2 ≤ ‖z‖ ∧
    ∃ U : Sq (Shift n), Compiles U (g*n) ∧
      ∀ x, ‖U x x - z * χ (x.1*x.2)‖ ≤ 1 / (2:ℝ)^l

theorem padded {z : ℂ} {U : Sq (Shift n)} (hs : s ≤ n)
    (hu : Compiles U g) (he : ∀ x, ‖U x x - z * χ (x.1*x.2)‖ ≤ 1 / (2:ℝ)^l) :
    ApproxBlock (z • phasePair (full s)) (g+6*n) (1/(2:ℝ)^l) := by
  refine ⟨_,(pull_compiles (embed_projection s n) hu).mono ?_,?_⟩
  · simp only [Shift,width_prod,width_word]
    omega
  · have e : z • phasePair (full s) = diagonal (fun x : Shift s => z * χ (x.1*x.2)) := by
      ext x y
      by_cases h : x = y <;> simp [h,phasePair,full_phase]
    rw [e]
    apply (operator_error_iff _ _ (by positivity)).mp
    apply diagonal_near (by positivity)
    intro x
    simpa only [embed_phase hs] using he (embed s n x)

private theorem accuracy (s : ℕ) {d : ℝ} (hd : d^2 ≤
    20 * (1/(2:ℝ)^(2*s+6) + 1/(2:ℝ)^(2*s+6))) :
    d ≤ 1/(2:ℝ)^s := by
  apply le_of_sq_le_sq _ (by positivity)
  refine hd.trans ?_
  rw [pow_add,div_pow,one_pow,Nat.mul_comm 2 s,pow_mul]
  field_simp
  norm_num

def factor (k g : ℕ) := 9*(303*((g+6)*(9*k+1))+72000)

/-- The precision loss on passing from a zero block to initialized
auxiliaries is absorbed by taking twice the desired exponent plus six. -/
theorem Raw.suffices (h : Raw k g) : ProductPhaseBound (factor k g) := by
  intro s hs
  let n := (9*k+1)*s
  have hn : s ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨z,hz,U,hu,he⟩ := h n (2*s+6) (by unfold n; nlinarith) (hs.trans hn)
  obtain ⟨_,⟨w,hw,V,hV,rfl⟩,hd⟩ := padded hn hu he
  have hF : IsIso (phasePair (full s)) := diagonal_iso fun _ => norm_turn _
  obtain ⟨W,hW,herr⟩ := calibrate_gates hV hF hz hd (2*s+6)
  have heq : factor k g * s = 9*(303*(g*n+6*n)+72000*s) := by
    unfold factor n
    ring
  refine ⟨_,?_,W,(Alphabet.of_gates hW).mono ?_ ?_,accuracy s herr⟩ <;>
    rw [heq] <;> omega

end UnitaryQFT.Product
