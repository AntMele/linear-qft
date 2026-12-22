import HexagonV2.Transport.Need

/-!
# Sharing labeled records between two degree lists

The payload contains the group number, both original degrees, and the
data. Its copies can be addressed by the rank returned by the same
replicator.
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

theorem bundle_cost (m p : ℕ) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun z : Degrees m p × (Fin m → A) => bundle z.1 z.2)
      (30*m*(width A+p+1)) 18 := by
  have hh := (Computes.copy (Degrees m p)).output (split_layout _ _ _).symm
  have hv := ((Computes.const _ (fun i : Fin m => (↑i.val : Word p))).fork
    (Computes.copy (Fin m → A))).output (split_layout _ _ _).symm
  have ht := (hh.tensor hv).output (split_layout _ _ _).symm
  simp only [Degrees,Counts,width_prod,width_array,Fintype.card_fin,width_word] at ht
  exact ht.mono (by ring_nf; omega) (by omega)

theorem bucket_width (p : ℕ) (A : Type) [Reg A] :
    width (Bucket p A) = 3*p + width A := by
  simp only [Bucket,width_prod,width_word]
  omega

theorem log_add (a w : ℕ) : Nat.clog 2 (a+w) ≤ a + Nat.clog 2 w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+w=a+w+1 by omega]
    have := log_step (a+w)
    omega

theorem batch_cost (c : ℕ) : ∃ C, BatchCost c C := by
  obtain ⟨a,ha⟩ := need_cost
  refine ⟨a+20*c+100,?_⟩
  intro m n p k h R hm hk hh A _ _ _
  have hs := ((ha h p m hh).onFirst (Fin m → A)).fork (bundle_cost m p A)
  have he := (hs.tensor (Computes.copy R.Coins)).seq (R.computes (Bucket p A))
  rw [bucket_width] at he
  refine he.mono ?_ ?_
  · have h₁ := Nat.mul_le_mul_right (p+1) (Nat.mul_le_mul_left a hm)
    have h₂ := Nat.mul_le_mul_right (width A+p+1) (Nat.mul_le_mul_left 30 hm)
    have h₃ := R.width_le
    have h₄ := Nat.mul_le_mul_left (c*2^k) hk
    ring_nf at h₁ h₂ h₃ h₄ ⊢
    omega
  · have hl : Nat.clog 2 (p+(3*p+width A)) ≤ 4*p + Nat.clog 2 (width A) := by
      rw [show p+(3*p+width A) = 4*p+width A by omega]
      exact log_add _ _
    have hv := Nat.mul_le_mul_left c (Nat.add_le_add hk hl)
    unfold time
    ring_nf at hv ⊢
    omega

end HexagonV2.Transport
