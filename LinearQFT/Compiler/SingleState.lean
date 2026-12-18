import LinearQFT.Compiler.Tail

/-! A worst-case Clifford+T bound for preparing a single phase state. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

def singlePrice (w : ℕ) := 1 + (16*w)*attemptPrice Bool (Sign.Flags w) (Sign.trialGates w)

theorem single_price_bound (w : ℕ) : singlePrice w ≤ 100000*(w+1)^2 := by
  simp only [singlePrice,attemptPrice,Sign.Flags,width_prod,width_word,width_bool,
    Sign.trialGates,Sign.cost]
  nlinarith [Nat.zero_le w]

theorem prepare_cat (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    {w : ℕ} (hw : 3 ≤ w) {c : ℂ} (hc : ‖c‖ = 1) :
    Compiled (Process.single (appendKet A (cat c))) (singlePrice w) (18/(2:ℝ)^w) := by
  obtain ⟨v,hv,he⟩ := Sign.trial_ready w hc
  let z := zeros (Sign.Flags w)
  change piece v z = Sign.raw w c at he
  obtain ⟨hy,hz⟩ := Sign.normalize hw hc
  have hp : 1/16 ≤ prob v z := by
    rw [prob,he]
    nlinarith [Sign.raw_lower hw hc]
  have hr := retry_error (A := A) (z := z) hv.norm hy (by rw [he]; exact hz) (16*w)
  have ht := hr.mono (success_tail hp (prob_le hv.norm z) w)
  have hc' := append_error (X := A) hy (cat_len _ hc) (Sign.normalized_error hw hc)
  refine ⟨_,?_,(ht.triangle hc').mono (by apply le_of_eq; ring)⟩
  simpa only [singlePrice,width_bool] using retry_cost (A := A) (z := z) hv (16*w)

end LinearQFT.Compiler
