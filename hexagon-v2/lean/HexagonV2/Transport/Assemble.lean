import HexagonV2.Transport.Plan

/-!
# Assembling the recursive copying circuit

At scale k+1, the first board sends halved multiplicities to scale k.
The second board collects the doubled ranks and the retained odd rows.
Their controls and all the checks of the recursive computation are
handled in parallel.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

namespace CopyPlan
variable (G : Board m (slots s k) k d b)
  (P : CopyPlan (slots s k) s k p d (single c d a))
  (H : Board (m+(slots s k+slots s k)) (slots s (k+1)) (k+1) d b)

theorem price_step (x : Counts m p) (h : total x ≤ 2^(k+1)) :
    price (charge d (live x), P.mask (G.smaller x), charge d (billable x (present (lifted G P x)))) ≤
      6*d*total x := by
  simp only [price_prod,charge_price]
  have h₁ := Nat.mul_le_mul_left d (live_le x)
  have h₂ := P.price_le (G.smaller x) (G.smaller_le x h)
  have h₃ := Nat.mul_le_mul_left d (G.half x h)
  have h₄ := Nat.mul_le_mul_left d (billable_card (lifted_requested G P x h))
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

def stepScript (A : Type) [Reg A] :
    Script (Source m p A) (Replicate.Data (slots s (k+1)) p A)
      (Pins m d × P.Coins × Pins (m+(slots s k+slots s k)) d) :=
  (G.down p A).seq (((P.script A).carry (Source m p A)).seq (H.up p A))

theorem step_budget (hc : Layers d b c) (ht : Threshold a) (hm : m ≤ slots s (k+1))
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    (stepScript G P H A).Many (slots s (k+1)) (k+1) (p+width A) (Script.scale (single c d a)) := by
  have hn := slots_mono s (Nat.le_succ k)
  have h₁ := (G.down_cost hc ht p A hm hn).larger le_rfl (Nat.le_succ k) le_rfl
  have h₂ := (H.up_cost hc ht p A hm hn le_rfl).larger le_rfl le_rfl
    (show allot c d (500+2*a) ≤ single c d a by unfold single; omega)
  have h₃ : width (Source m p A) ≤ slots s (k+1)*(p+width A+1) := by
    rw [source_width]
    exact Nat.mul_le_mul hm (by omega)
  rw [slots_succ] at h₁ h₃
  have hh := Script.sandwich h₁ (P.budget A)
    (h₂.larger (slots_succ s k).le le_rfl le_rfl) h₃
  exact hh.mono (slots_succ s k).ge le_rfl le_rfl le_rfl le_rfl

def push (hc : Layers d b c) (ht : Threshold a) (hm : m ≤ slots s (k+1)) :
    CopyPlan m s (k+1) p d (single c d a) where
  Coins := Pins m d × P.Coins × Pins (m+(slots s k+slots s k)) d
  labels x := H.returned x (lifted G P x)
  mask x := (charge d (live x), P.mask (G.smaller x), charge d (billable x (present (lifted G P x))))
  expected x := (wires G.port (k+1) (paired x), P.expected (G.smaller x),
    wires H.port (k+1+1) (moving x (present (lifted G P x))))
  script A _ := stepScript G P H A
  requested x hx := by
    intro T _
    exact H.returned_requested (lifted_requested G P x hx) hx
  price_le := price_step G P
  answers A _ x y hx hy := by
    have h₁ := G.down_answers x y hy
    have h₂ := (lifted_answers G P x y hx).carry (x,y)
    have h₃ := H.up_answers x (lifted G P x) y hy
    exact h₁.seq (h₂.seq h₃)
  budget A _ _ _ := step_budget G P H hc ht hm A

theorem plan (S : Stock s d b) (hc : Layers d b c) (ht : Threshold a)
    (k p : ℕ) (hm : m ≤ slots s k) :
    Nonempty (CopyPlan m s k p d (single c d a)) := by
  induction k generalizing m with
  | zero => exact ⟨last (S.board m 0 (by omega)) hc ht hm p⟩
  | succ k ih =>
    obtain ⟨P⟩ := ih (m:=slots s k) le_rfl
    have hs := slots_succ s k
    exact ⟨push (S.board m k (by omega)) P
      (S.board (m+(slots s k+slots s k)) (k+1) (by omega)) hc ht hm⟩

end CopyPlan

end HexagonV2.Transport
