import UnitaryQFT.Synthesis.Program

/-!
For circuit existence, the two phase corrections can act on one whole
short register. The scalar in the average need not be computed efficiently.
This eliminates both the signed sampling and the residual selector from
the nonuniform bound. It gives no claim about classical generation time.
-/

noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Circuit Finset Matrix Shifts Encoding Twirl
open scoped Matrix.Norms.L2Operator

variable {K g G P k : ℕ}

theorem core_at_power (hc : Cores K G) (hp : ∃ n : ℕ, P = 2^n)
    (hP : 256*(K+17) ≤ P) :
    ∃ X : Sq (Word P), Compiles X (G*P) ∧ 1/2 ≤ ‖overlap X‖ := by
  obtain ⟨n,rfl⟩ := hp
  have hn : 8 ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (by norm_num;omega : (2:ℕ)^8 ≤ 2^n)
  let p := 2^(n-8) - 1
  have he : 256 * 2^(n-8) = (2:ℕ)^n := by
    change 2^8 * 2^(n-8) = _
    rw [← pow_add,Nat.add_sub_of_le hn]
  have hw : wordWidth p = 2^n := by
    unfold wordWidth exponent p
    rw [Nat.sub_add_cancel (one_le_pow₀ (by decide : (1:ℕ) ≤ 2)), he,
      Nat.clog_pow _ _ (by decide)]
  rw [← hw]
  exact hc p (by unfold p;omega) (Nat.lt_two_pow_self.le.trans' (by unfold p;omega))

theorem local_phase (hp : LocalProducts g) (hs : 1 ≤ P) :
    ApproxBlock (phasePair (full P)) (g*P) (1/(2:ℝ)^(16*P)) := by
  obtain ⟨f,_,_,he,hf⟩ := hp P hs
  refine ⟨_,hf,(operator_error_iff _ _ (by positivity)).mp
    (diagonal_near (by positivity) fun z => ?_)⟩
  rw [Batch.localGate,full_phase,← mul_sub_one,norm_mul]
  simpa using he z

def directCost (G g : ℕ) := 303*(3*G+2*g+30000)

theorem short_at_power {X : Sq (Word P)} (hx : Compiles X (G*P))
    (hβ : 1/2 ≤ ‖overlap X‖)
    (hp : ApproxBlock (phasePair (full P)) (g*P) (1/(2:ℝ)^P))
    (hl : 2*k+6 ≤ P) : ShortAt P k (directCost G g) := by
  have ht := single_twirl hx hp
  obtain ⟨_,⟨w,hw,U,hU,rfl⟩,he⟩ := remove_factor (qft_iso _) hβ ht (2*k+6)
  have hc' : finalCost (3*(G*P)+90*P+2*(g*P)+4) (2*k+6) ≤ directCost G g * P := by
    unfold finalCost directCost
    ring_nf
    omega
  refine ⟨w,hw.trans hc',U,routed (hU.mono hc' hc'),(operator_error_iff _ _ (by positivity)).mpr ?_⟩
  have hd : 1 / (2:ℝ)^P ≤ 1/2^(2*k+6) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hl)
  refine le_of_sq_le_sq ((joint_sq_le (init_iso _) hU.iso (qft_iso _)).trans
    ((mul_le_mul_of_nonneg_left he (by norm_num)).trans ?_)) (by positivity)
  have hh : 64 * (1/(2:ℝ)^(2*k+6)) = (1/2^k)^2 := by
    rw [pow_add,mul_comm 2 k,pow_mul]
    field_simp
    norm_num
  linarith [show 0 < 1 / (2:ℝ)^(2*k+6) by positivity]

theorem short_from_phases (hc : Cores K G)
    (hp : ∀ P : ℕ, 1 ≤ P → ApproxBlock (phasePair (full P)) (g*P) (1/(2:ℝ)^P)) :
    Short (256*(K+17)) (directCost G g) := by
  intro P k hpow hsize
  have hP : 256*(K+17) ≤ P := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hsize
  obtain ⟨X,hx,hβ⟩ := core_at_power hc hpow hP
  exact short_at_power hx hβ (hp P (by omega)) (by nlinarith)

theorem direct_short (hc : Cores K G) (hp : LocalProducts g) :
    ∃ K G : ℕ, 0 < K ∧ Short K G := by
  refine ⟨_,_,by positivity,short_from_phases (g:=g) hc ?_⟩
  intro P hP
  exact (local_phase hp hP).mono le_rfl (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega)))

end UnitaryQFT.Dyadic
