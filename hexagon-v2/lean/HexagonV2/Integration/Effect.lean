import HexagonV2.Integration.Payment
import HexagonV2.Integration.Average

/-!
# Recovering the intended weight of each trial

With enough room for the remote addresses, only the finite payment
cutoff can affect the weight. When the addresses exceed the capacity,
the intended weight itself is small. A malformed record contributes
nothing in either description.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open UnitaryQFT.Preprocessing.Wired.Multiplicity (degree)
open scoped Classical

variable {p q t g m D u a c n h k r e : ℕ}

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 950000

namespace Setup

variable {s B : ℕ} (Z : Setup p q t g s c r e B)
  (T : HexagonV2.Degrees.Sampler (2^Z.w) p a)
  (R : Replicator (2^Z.w) n p Z.k c)
  (K : Checker n p (2^Z.h) r)
  (L : BatchReader n Z.h Z.k (Z.D+2) Z.u e)

theorem weighted_eq (α β : Correction.Data q g)
    (y : Transport.Degrees (2^Z.w) p) (z : Trial n Z.h p) (ha : active y.1 y.2) :
    weightedTrial T R Z.h t Z.D α β y z =
      if good R t Z.D α β y z then
        dots q t g Z.D (book R y z) * Pay.ideal (baseCost T y) (due q (book R y z))
      else 0 := by
  have hm : 2^Z.w ≤ 2^p :=
    (Nat.le_mul_of_pos_right _ (by positivity : 0 < 2^Z.D)).trans_eq Z.groups
  rw [weightedTrial, contributionAt, factors_eq hm t Z.D α β y.1 y.2 (path R Z.h y) z.1]
  rw [good,Pay.ideal,(Z.totals R z ha).2]
  by_cases hc : clean t Z.D α β (book R y z) <;>
    by_cases hw : works y.1 y.2 (path R Z.h y) z.2 <;>
      simp only [book] at hc ⊢ <;> simp [hc,hw,pow_add]
  ring

theorem effect_error (α β : Correction.Data q g)
    (y : Transport.Degrees (2^Z.w) p) (z : Trial n Z.h p) (ha : active y.1 y.2) :
    ‖avg (effect T R K L t α β y z) - weightedTrial T R Z.h t Z.D α β y z‖ ≤
      1/(2:ℝ)^(8*2^p) := by
  rw [effect_average, Z.weighted_eq T R α β y z ha]
  by_cases hg : good R t Z.D α β y z
  · have hr := hg.1.1
    rw [if_pos hg]
    by_cases hw : within q Z.D Z.k Z.u (book R y z)
    · rw [if_pos ⟨hg,hw⟩]
      exact payment_bound (dots_norm _ _ _ _ _) _ (Z.enough T R K L z ha hr hw)
    · rw [if_neg (fun h => hw h.2)]
      exact omission_bound (dots_norm _ _ _ _ _) (Z.overflow T R z ha hr hw)
  · rw [if_neg hg,if_neg (fun h => hg h.1),sub_self,norm_zero]
    positivity

variable {T R K L} {P Q : Correction.Data q g × Bits T R K L → ℂ}

theorem pointwise
    (he : ∀ (α β : Correction.Data q g) (b : T.Coins) (z : Trial n Z.h p)
      (w : Extra R K L × Pay.Coins (8*2^p)),
      P (α,b,z,w) * Q (β,b,z,w) =
        if (T.run b).2.1 then effect T R K L t α β (T.run b).1 z w else 0) :
    Pointwise T R K L t P Q := by
  intro α β b z
  simp_rw [he]
  by_cases hb : (T.run b).2.1 = true
  · have ha := ((T.valid _ b).mp ⟨hb,rfl⟩).1
    simp only [hb,if_true]
    exact Z.effect_error T R K L α β (T.run b).1 z ha
  · simp only [if_neg hb,avg,sum_const_zero,zero_div,sub_self,norm_zero]
    positivity

end Setup

end HexagonV2.Ports
