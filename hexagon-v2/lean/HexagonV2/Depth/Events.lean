import HexagonV2.Depth.Precision

/-!
# Reading two bits

We encode an event by a diagonal reflection, so the loss of the test
is exactly its failure probability. Three disjoint events cannot all
have success probability greater than one third on the same state.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT
open UnitaryQFT.Precision (loss loss_sq)
open scoped ComplexConjugate

variable {X : Type} [Fintype X] [DecidableEq X] {u v : Ket X} {R U : Sq X}

/- The error in any reflection test increases by at most the vector error. -/
omit [DecidableEq X] in
theorem loss_change (hr : IsIso R) (hu : len u = 1) (hv : len v = 1) :
    loss R v ≤ loss R u + len (u-v) := by
  have ha := (Complex.re_le_norm _).trans (cauchy (u-v) (R *ᵥ u))
  have hb := (Complex.re_le_norm _).trans (cauchy v (R *ᵥ (u-v)))
  rw [hr,hu,mul_one,star_sub,sub_dotProduct,Complex.sub_re] at ha
  rw [hr,hv,one_mul,mulVec_sub,dotProduct_sub,Complex.sub_re] at hb
  unfold loss; linarith

theorem loss_preserved (hu : IsIso U) (hc : Commute R U) :
    loss R (U *ᵥ u) = loss R u := by
  rw [loss_pull,Matrix.mul_assoc,hc.eq,← Matrix.mul_assoc,hu.gram,Matrix.one_mul]

def event (p : X → Bool) : Sq X := diagonal fun x => if p x then 1 else -1

theorem event_iso (p : X → Bool) : IsIso (event p) := by
  apply diagonal_iso
  intro i; split <;> simp

theorem event_pass (p : X → Bool) (x : X) (h : p x = true) :
    event p *ᵥ basis x = basis x := by
  funext y
  by_cases he : y = x
  · subst y; simp [event,diag_vec,h]
  · simp [event,diag_vec,basis,he]

theorem event_loss (p : X → Bool) (hu : len u = 1) :
    loss (event p) u = ∑ x, if p x then 0 else ‖u x‖^2 := by
  have hh := loss_sq (event_iso p) hu
  rw [len_sq] at hh
  apply mul_left_cancel₀ (show (4:ℝ) ≠ 0 by norm_num)
  rw [hh,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.sub_apply,event,diag_vec]
  cases p x
  · simp only [Bool.false_eq_true,if_false,neg_mul,one_mul,sub_neg_eq_add,← two_mul,norm_mul,mul_pow]
    norm_num
  · simp

def pairEvent {w : ℕ} (i j : Fin w) (b c : Bool) (x : Fin w → Bool) : Bool :=
  (x i == b) && (x j == c)

theorem pair_support {w : ℕ} (i j : Fin w) (b c : Bool) :
    Supported {i,j} (event (pairEvent i j b c)) := by
  apply diagonal_support
  intro m hm x
  simp [pairEvent,hm i (by simp),hm j (by simp)]

theorem three_events {w : ℕ} (i j : Fin w) {ψ : Ket (Fin w → Bool)} (hu : len ψ = 1) :
    2 ≤ loss (event (pairEvent i j false false)) ψ +
        loss (event (pairEvent i j true true)) ψ +
        loss (event (pairEvent i j false true)) ψ := by
  rw [event_loss _ hu,event_loss _ hu,event_loss _ hu,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  calc
    (2:ℝ) = 2 * ∑ x, ‖ψ x‖^2 := by rw [← len_sq,hu]; norm_num
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x _
      simp only [pairEvent]
      by_cases hi : x i = true <;> by_cases hj : x j = true <;>
        simp [hi,hj] <;> nlinarith [sq_nonneg ‖ψ x‖]

end HexagonV2
