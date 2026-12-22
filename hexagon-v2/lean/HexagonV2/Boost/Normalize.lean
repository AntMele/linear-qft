import HexagonV2.Boost.Limits
import HexagonV2.Arithmetic.CompareWord
import HexagonV2.Physical.Select

/-!
# Gate lists for rounded amplitude amplification

The acceptance integer is a parameter of this circuit. The cost here
counts a hardwired threshold comparison, independently of how that
integer is found classically.
-/

noncomputable section
namespace HexagonV2.Boost
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Shifts
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Twice HexagonV2.Correction
open scoped ComplexConjugate Matrix.Norms.L2Operator Kronecker

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] {m p a c k g d n q : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


structure Control where
  M : ℕ
  tests : Tester M
  D : ℕ
  compare : ∀ s t, Computes (fun x : Word s => decide (t ≤ x.val))
        (D*(s+1)) (D*(Nat.clog 2 s+1))

theorem control_exists : Nonempty Control := by
  obtain ⟨M,hm⟩ := threshold_cost
  obtain ⟨D,hd⟩ := ge_cost
  exact ⟨⟨M,hm,D,hd⟩⟩

def coin (p a : ℕ) (x : Word (p+1)) :=
  signs p a ((ZMod.finEquiv (2^(p+1))).symm x)

theorem val_eq (n : ℕ) [NeZero n] (x : ZMod n) :
    ((ZMod.finEquiv n).symm x).val = x.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem coin_eq (p a : ℕ) :
    coin p a = fun x : Word (p+1) => Physical.sign (decide (2^p+a ≤ x.val)) := by
  funext x
  let i := (ZMod.finEquiv (2^(p+1))).symm x
  have he : i.val = x.val := val_eq _ _
  change fourPhase (2^(p+1)) (2^p+a) (2^(p+1)) (2^(p+1)) i = _
  unfold fourPhase
  rw [if_pos i.isLt,he]
  by_cases h : x.val < 2^p+a
  · simp [h,Physical.sign,h.not_ge]
  · simp [h,Physical.sign,le_of_not_gt h]

theorem coin_cost (H : Control) (hn : Limits n q) (hp : p+1 ≤ c*n) (a : ℕ) :
    Builds (diagonal (coin p a)) (rate c H.D*n) (rate c H.D*q) := by
  have h₁ := Nat.mul_le_mul_left H.D (hn.incr hp)
  have h₂ := Nat.mul_le_mul_left H.D (hn.clog hp)
  have h₃ := hn.size
  have h₄ := hn.layers
  rw [coin_eq]
  apply (H.compare _ _).signPhase.mono <;> unfold rate <;>
    ring_nf at h₁ h₂ ⊢ <;> omega

variable [Reg A] [Reg B] {U : Sq (A × B)}

def applyRate (H : Control) (c k : ℕ) := k+rate c H.D+72*(c+1)

theorem preamplifier (H : Control) (hn : Limits n q) (hu : Builds U (k*n) (k*q))
    (hp : p+1 ≤ c*n) (a : ℕ) :
    Builds (ordinary (p+1) (applyPhase U (signs p a)))
      (applyRate H c k*n) (applyRate H c k*q) := by
  have hs := coin_cost H hn hp a
  have hw := ((word_hadamards (p+1)).right B).right A
  have h₁ : k*q ≤ (k+rate c H.D)*q := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have h₂ : rate c H.D*q ≤ (k+rate c H.D)*q := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  have he := ((hu.mono le_rfl h₁).tensor (hs.mono le_rfl h₂)).reorder
    (Wiring.assoc A B (Word (p+1))).symm
  rw [coin_changes,coin_word]
  have hq := hn.layers
  exact (hw.seq (he.seq hw.adjoint)).mono
    (by unfold applyRate; ring_nf at hp ⊢; omega) (by unfold applyRate; ring_nf; omega)

def boostRate (H : Control) (c k : ℕ) :=
  9*applyRate H c k+2*rate (c+c) H.M+334

theorem normalize (H : Control) (hn : Limits n q) (hu : Builds U (k*n) (k*q))
    (hw : width B ≤ c*n) (hp : p+1 ≤ c*n) (a : ℕ) :
    Builds (ordinary (p+1) (normalizedCircuit (init A (zeros B)) U p a))
      (boostRate H c k*n) (boostRate H c k*q) := by
  have he : width (B × Word (p+1)) ≤ (c+c)*n := by
    rw [width_prod,width_word,add_mul]; omega
  rw [ordinary_normalized,← zeros_word (p+1),← zeros_prod]
  exact gain H.tests hn (preamplifier H hn hu hp a) he

end HexagonV2.Boost
