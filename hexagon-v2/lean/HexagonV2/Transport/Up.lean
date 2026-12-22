import HexagonV2.Transport.Back
import HexagonV2.Transport.Compress

/-!
# Returning two child copies and the saved rows

Each row enters one fixed-degree board. The counts and child marks are
retained so that the parallel checks can reconstruct the assigned
ports and the charged bits.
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

theorem full_width (p : ℕ) (A : Type) [Reg A] :
    width (Full p A) = p + width A + 1 := by
  simp only [Full,width_prod,width_word,width_bool]
  omega

theorem data_width (m p : ℕ) (A : Type) [Reg A] :
    width (Replicate.Data m p A) = m * (p+width A+1) := by
  change width (Replicate.Rows m (Word p × A)) = _
  rw [rows_width,width_prod,width_word]

theorem source_width (m p : ℕ) (A : Type) [Reg A] :
    width (Source m p A) = m * (p+width A) := by
  simp only [Source,Counts,width_prod,width_array,Fintype.card_fin,width_word]
  ring

theorem wide_width (m d : ℕ) (A : Type) [Reg A] :
    width (Wide m d A) = width A * (m*d) := by
  simp only [Wide,Pins,width_array,Fintype.card_fin,width_bool,mul_one]
  rfl

namespace Board
variable (G : Board (m+(n+n)) l k d b)

def up (p : ℕ) (A : Type) [Reg A] :
    Script (Incoming m n p A) (Replicate.Data l p A) (Pins (m+(n+n)) d) :=
  G.pulse backRows heads checklist (splitRows (Fin l) Bool (Word p × A))

omit [Fintype A] [DecidableEq A] in
theorem up_answers (x : Counts m p) (v : Labels m n p) (y : Fin m → A)
    (hy : Blank (live x) y) :
    (G.up p A).Answers (ranked v y,x,y) (ranked (G.returned x v) y)
      (charge d (billable x (present v))) (wires G.port (k+1) (moving x (present v))) := by
  have he := (back_matches x v y).delivery G
  rw [present_merge] at he
  rw [returned,← he]
  exact G.pulse_answers _ _ _ _ _ _ _ rfl (back_blank v hy)

theorem up_cost (hc : Layers d b c) (ht : Threshold a) (p : ℕ)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] {L : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) (hl : l ≤ L) :
    (G.up p A).One L k (p+width A) (allot c d (500+2*a)) := by
  have ho := (Computes.copy (Fin l → Full p A)).output (split_layout _ _ _)
  rw [width_array,Fintype.card_fin,full_width] at ho
  refine G.one hc (back_cost m n p A) (heads_cost m n p A) (checklist_cost ht m n p) ho
    (by omega) hl (full_width p A).le ?_ (by omega) ?_
  · have h₁ := Nat.mul_le_mul_right (p+width A+1)
      (Nat.mul_le_mul_left 90 (show m+n ≤ 2*L by omega))
    have h₂ := Nat.mul_le_mul_right p hm
    have h₃ := Nat.mul_le_mul_right (p+1)
      (Nat.mul_le_mul_left (a+50) (show m+n ≤ 2*L by omega))
    have h₄ := Nat.mul_le_mul_right (p+width A+1) hl
    ring_nf at h₁ h₂ h₃ h₄ ⊢
    omega
  · exact Nat.mul_le_mul (by omega) (Nat.add_le_add_right
      (Nat.clog_mono_right 2 (Nat.le_add_right p _)) _)

end Board

end HexagonV2.Transport
