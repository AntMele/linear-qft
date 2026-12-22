import HexagonV2.Frame.Window
import HexagonV2.Physical.Masks

/-!
# Selecting the small offsets and frequencies

We retain a separate rejection bit per word. All flags must be zero
in the block used for amplification.
-/

noncomputable section
namespace HexagonV2.Frame
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open HexagonV2.Overlap HexagonV2.Checks HexagonV2.Scan
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ} {η ε : ℝ}
open HexagonV2.Arrange HexagonV2.Simulation HexagonV2.Correction HexagonV2.Twice


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def outside (t : ℕ) (x : Word q) :=
  decide (t ≤ x.val) && !decide (2^q+1-t ≤ x.val)

theorem outside_ok (t : ℕ) (x : Word q) :
    outside t x = false ↔ |signed x| < (t:ℤ) := by
  rw [signed_abs]
  simp only [outside,Bool.and_eq_false_imp,Bool.not_eq_false',decide_eq_true_eq]
  have := ZMod.val_lt x
  omega

theorem outside_cost :
    ∃ c, ∀ q t : ℕ, Computes (outside (q:=q) t) (c*(q+1)) (c*(q+1)) := by
  obtain ⟨a,ha⟩ := Arithmetic.ge_cost
  obtain ⟨b,hb⟩ := Local.of_fun (fun z : Bool × Bool => z.1 && !z.2)
  refine ⟨2*a+b,?_⟩
  intro q t
  have he := Nat.mul_le_mul_left a (Nat.add_le_add_right (round_length q).2 1)
  exact (((ha q t).fork (ha q (2^q+1-t))).seq hb).mono (by ring_nf; omega)
    (by ring_nf at he ⊢; omega)

theorem row_test {f : Word q → Bool} (h : Computes f (c*(q+1)) (c*(q+1)))
    (k : In q g → Prop) [DecidablePred k] (he : ∀ x, (∀ i, f (x.2 i) = false) ↔ k x) :
    Builds (diagonal (fun x => if k x then (1:ℂ) else 0))
      ((19*c)*((g+1)*(q+1))) ((19*c+9)*(q+1)) := by
  have hh := ((h.rows (Fin g)).onSecond (Wide q (g+1))).test k (fun x => by
    rw [← he x,zeros_array]
    exact funext_iff)
  exact hh.mono (by rw [Fintype.card_fin]; ring_nf; omega) (by ring_nf; omega)

theorem output_test :
    ∃ c : ℕ, ∀ q g t : ℕ,
      Builds (filterOut (2^q) g t) (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨c,hc⟩ := outside_cost
  refine ⟨19*c+9,?_⟩
  intro q g t
  have h := row_test (g:=g) (hc q t) (fun x => valid t x.2)
    (fun x => forall_congr' (fun i => outside_ok t (x.2 i)))
  exact h.mono (Nat.mul_le_mul_right _ (by omega)) le_rfl

theorem input_test :
    ∃ c : ℕ, ∀ q g t : ℕ,
      Builds (cutoff (2^q) g t) (c*((g+1)*(q+1))) (c*(q+1)) := by
  obtain ⟨c,hc⟩ := Arithmetic.ge_cost
  refine ⟨19*c+9,?_⟩
  intro q g t
  have hh := (hc q t).mono le_rfl
    (Nat.mul_le_mul_left c (Nat.add_le_add_right (round_length q).2 1))
  have h := row_test (g:=g) hh (fun x => allowed t x.2)
    (fun x => by simp [allowed])
  exact h.mono (Nat.mul_le_mul_right _ (by omega)) le_rfl

end HexagonV2.Frame
