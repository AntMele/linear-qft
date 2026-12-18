import LinearQFT.Factory.Fresh

/-!
Lemma IV.5. The comparison state factors, while the actual input may have
arbitrary correlations with a reference. The theorem is stated for any
upper bound on the incoming trace error and any reference in the trace
unit ball.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder
open scoped Real

variable {p h w : ℕ}

theorem band_exists {τ : ℝ} (hτ : 0 < τ) : ∃ w : ℕ, 1 ≤ w ∧ alpha w ≤ τ/4 := by
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (12 * π^2 / (τ/4))
    (by norm_num : (1:ℝ) < 4)
  refine ⟨w+1, Nat.le_add_left _ _, ?_⟩
  have hh : 12 * π^2 / (τ/4) ≤ 4^(w+1) :=
    hw.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  rwa [alpha, div_le_iff₀ (by positivity), mul_comm (τ/4), ← div_le_iff₀ (by positivity)]

def rate (τ : ℝ) (w : ℕ) := relEntropy (τ/2) (alpha w)

theorem rate_pos {τ : ℝ} (hτ : 0 < τ) (h1 : τ < 1) (hw : alpha w ≤ τ/4) :
    0 < rate τ w :=
  relEntropy_pos (alpha_pos _) (by linarith) (by linarith)

def roundError (p m : ℕ) (κ : ℝ) := 4 * p * Real.exp (-(m * κ))

theorem roundError_nonneg (p m : ℕ) (κ : ℝ) : 0 ≤ roundError p m κ := by
  unfold roundError
  positivity

theorem batch_estimate (C : Code h) (hw : alpha w ≤ C.τ/4) (p : ℕ) :
    2 * (batchLaw p w (4*h)).prob (fun x => ¬ good (C.τ/2) x) ≤
      roundError p (4*h) (rate C.τ w) := by
  have H := bad_probability p w (4*h) (t := C.τ/2)
    (by linarith [C.tau_pos]) (by linarith [C.tau_lt])
  refine (mul_le_mul_of_nonneg_left H (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  unfold roundError rate
  apply le_of_eq
  ring

theorem ideal_round (C : Code h) (hw : alpha w ≤ C.τ/4) (p : ℕ) :
    TraceLE ((round C p w).act (pureState (seeds p h)) - pureState (clean p (4*h)))
      (roundError p (4*h) (rate C.τ w)) := by
  rw [round_ensemble]
  refine (TraceLE.consensus _ _ _ (good (C.τ/2)) (TraceLE.normalized (clean_norm _ _))
    (fun x => (component_tp C x).contract (TraceLE.normalized (seeds_norm _ _)))
    (fun x hx => component_correct C x (good_correctable C x hx))).mono (batch_estimate C hw p)

variable {A : Type} [Fintype A] [DecidableEq A]

theorem ideal_with_reference (C : Code h) (hw : alpha w ≤ C.τ/4)
    (p : ℕ) {σ : Sq A} (hs : TraceLE σ 1) :
    TraceLE (((round C p w).withRef A).act (tensor (pureState (seeds p h)) σ) -
      tensor (pureState (clean p (4*h))) σ) (roundError p (4*h) (rate C.τ w)) := by
  rw [Process.act_tensor, round_ensemble, average_tensor]
  refine (TraceLE.consensus _ _ _ (good (C.τ/2)) (hs.tensor_pure_left (clean_norm _ _))
    ?_ ?_).mono (batch_estimate C hw p)
  · intro x
    rw [← Process.act_tensor]
    exact ((component_tp C x).withRef A).contract (hs.tensor_pure_left (seeds_norm _ _))
  · intro x hx
    rw [component_correct C x (good_correctable C x hx)]

theorem round_error (C : Code h) (hw : alpha w ≤ C.τ/4)
    {ρ : Sq (Checks p h × A)} {σ : Sq A} {d : ℝ}
    (hs : TraceLE σ 1) (he : TraceLE (ρ - tensor (pureState (seeds p h)) σ) d) :
    TraceLE (((round C p w).withRef A).act ρ - tensor (pureState (clean p (4*h))) σ)
      (d + roundError p (4*h) (rate C.τ w)) := by
  have H := ((round_tp C p w).withRef A).contract he
  rw [Process.act_sub] at H
  exact H.triangle (ideal_with_reference C hw p hs)

end LinearQFT.Factory
