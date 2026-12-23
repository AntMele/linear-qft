import HexagonV2.Uniform.Direct
import HexagonV2.Switch.List

/-!
# Deterministic generation of parallel QFT circuits

The ordinary and controlled programs return physical layers in time
order and require no supplied size constant. We use one extra bit of
accuracy to show that both searches succeed at a constant multiple
of the target budgets. This is an exhaustive algorithm. We give no
bound on the time needed to find the gate lists.
-/

namespace HexagonV2.Uniform
open LinearQFT LinearQFT.Circuit UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} {n w a m d g k i : ℕ}

/-- The termination argument alone may use the serial generator. -/
theorem termination (n m : ℕ) : Ready (plainData n) m ∧ Ready (controlledData n) m := by
  obtain ⟨_,h⟩ := Generate.uniform
  constructor
  · intro hn
    obtain ⟨_,_,_,hp,_⟩ := h n hn (m+1) _ le_rfl
    exact ready (plain_valid n) hp hn
  · intro hn
    obtain ⟨_,_,_,_,hc⟩ := h n hn (m+1) _ le_rfl
    exact ready (controlled_valid n) hc hn

def plain (n m : ℕ) : Plan n := generate (plainData n) m (termination n m).1

def controlled (n m : ℕ) : Plan (1+n) :=
  let v := plain n m
  if v.gates.length ≤ Nat.clog 2 (n+m)+1 then direct v
  else generate (controlledData n) m (termination n m).2

theorem correct (n m : ℕ) (hn : 0 < n) (ε : ℝ) (he : 1/(2:ℝ)^m ≤ ε) :
    Meets (plain n m).gates (plainWires n) (qft n) ε ∧
    Meets (controlled n m).gates (controlledWires n) (ctrl (qft n)) ε := by
  have hp := accurate (plain_valid n) (termination n m).1 hn he
  refine ⟨hp,?_⟩
  by_cases hs : (plain n m).gates.length ≤ Nat.clog 2 (n+m)+1
  · have eq : controlled n m = direct (plain n m) := by simp only [controlled,if_pos hs]
    rw [eq]
    exact direct_correct hp ((by positivity : 0 ≤ 1/(2:ℝ)^m).trans he)
  · have eq : controlled n m = generate (controlledData n) m (termination n m).2 := by
      simp only [controlled,if_neg hs]
    rw [eq]
    exact accurate (controlled_valid n) (termination n m).2 hn he

theorem from_printed [Reg A] [Fintype A] [DecidableEq A] {e : Pos A ≃ Fin w}
    {U : Sq A} {D : TargetData A n w} {c : ℕ} (hv : D.Valid U e) (hn : 0 < n)
    (hi : Switch.Printed c n (m+1) e U (1/2^(m+1))) :
    (trial D m (c*2)).isSome := by
  obtain ⟨a,xs,ha,hg,hd,hm⟩ := hi
  have hw : c*(n+(m+1)) ≤ c*2*(n+m) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left c (by omega)
  have hc : Nat.clog 2 (n+(m+1)) ≤ Nat.clog 2 (n+m)+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_succ]
    have := Nat.le_pow_clog (by decide : 1 < 2) (n+m)
    omega
  have hr : c*(Nat.clog 2 (n+(m+1))+1) ≤ c*2*(Nat.clog 2 (n+m)+1) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left c (by omega)
  obtain ⟨layers,hx,hl,ht⟩ := hd
  exact trial_complete hv (ha.trans hw) (hg.trans hw) ⟨layers,hx,hl,ht.trans hr⟩ hm

theorem sufficient (h : Frame.Restores) :
    ∃ c : ℕ, ∀ n m : ℕ, 0 < n →
      (trial (plainData n) m c).isSome ∧ (trial (controlledData n) m c).isSome := by
  obtain ⟨c,hc⟩ := Switch.controlled_lists (Frame.all_widths (Frame.one_block h))
  refine ⟨c*2,fun n m hn => ?_⟩
  obtain ⟨hp,ht⟩ := hc n (m+1) hn _ le_rfl
  exact ⟨from_printed (plain_valid n) hn hp,from_printed (controlled_valid n) hn ht⟩

/-- Both generators take only the two integer parameters. The error
tolerance appears in the guarantee and need not be representable. -/
theorem parallel (h : Frame.Restores) :
    ∃ c : ℕ, ∀ n m : ℕ, 0 < n → ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      (plain n m).Guarantee n m c (plainWires n) (qft n) ε ∧
      (controlled n m).Guarantee n m c (controlledWires n) (ctrl (qft n)) ε := by
  obtain ⟨c,hc⟩ := sufficient h
  refine ⟨75*c+75,fun n m hn ε he => ?_⟩
  obtain ⟨hp,ht⟩ := hc n m hn
  have h₁ := generated (plain_valid n) (termination n m).1 hn hp he
  have h₂ := generated (controlled_valid n) (termination n m).2 hn ht he
  refine ⟨h₁.mono (by omega),?_⟩
  rw [controlled]
  split
  · exact direct_guarantee h₁ hn ((by positivity : 0 ≤ 1/(2:ℝ)^m).trans he) (by assumption)
  · exact h₂.mono (by omega)

end HexagonV2.Uniform
