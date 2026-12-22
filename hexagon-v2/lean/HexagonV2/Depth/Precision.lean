import HexagonV2.Depth.Probe

/-! # Depth forced by the precision of a single output qubit -/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit
open UnitaryQFT UnitaryQFT.Preprocessing UnitaryQFT.Precision

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n a d : ℕ} {e : Pos A ≃ Fin w} {l : List (Gate (w+a))}
  {V : Sq A} {ε : ℝ}

/-- The error is assumed only for the reduced data channel. We do not
assume the pruned circuit approximates the transform on any other test. -/
theorem precision_cone (T : Tests n V) (hs : Scheduled l d)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    ∃ k : ℕ, k+1 ≤ 2^d ∧ (1 : ℝ) ≤ 2^(k+5) * ε := by
  obtain ⟨k,hk,hprune⟩ := prune_test e hs T.probe
  have hw := (physical_cost e l).iso
  have hφ := (T.iso (basis T.input)).trans (len_basis _)
  have hc := loss_diamond T.probe.iso T.pass hφ
    (T.output hw (physical_diamond e l T.iso hd) T.input)
  let x : A × Word a := (T.input,0)
  have hx : (physical e l * init A (0 : Word a)) *ᵥ basis T.input =
      physical e l *ᵥ basis x := by
    funext y; rcases y with ⟨y,r⟩; simp only [x,mul_basis,mul_init]
  rw [hx,hprune] at hc
  obtain ⟨S,_,_,hl⟩ := circuit_gap (physical_cost e k) (T.probe.left (Word a)) x
  rw [Probe.left_op] at hl
  refine ⟨k.length,hk,?_⟩
  calc
    (1 : ℝ) ≤ 2^S.card := one_le_pow₀ (by norm_num)
    _ ≤ _ := hl
    _ ≤ (2:ℝ)^(k.length+6) * (ε/2) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by rw [pow_succ]; ring

/-- This yields depth at least log₂(log₂(1/ε) − 4) whenever the latter
is defined. The integer form is convenient for combining lower bounds. -/
theorem depth_precision (T : Tests n V) (hp : 0 < ε) (hs : Scheduled l d)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    precision ε ≤ 2^d + 4 := by
  obtain ⟨k,hk,h⟩ := precision_cone T hs hd
  have hle : (1:ℝ)/ε ≤ 2^(k+5) := (div_le_iff₀ hp).mpr h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hle
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hlog
  exact (Nat.ceil_le.mpr hlog).trans (by omega)

end HexagonV2
