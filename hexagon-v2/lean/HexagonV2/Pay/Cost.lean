import HexagonV2.Pay.Count

/-!
# Size and depth of the final comparison

We join every charged position, three permanently marked bits and
the prefixes of the fresh bits. One population count suffices.
-/

noncomputable section
namespace HexagonV2.Pay
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Marks HexagonV2.Arithmetic HexagonV2.Scan
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical
variable {p g n s k w c a b d r u v m : ℕ} {A B : Type} [Reg A] [Reg B]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


def approve (z : Word s × A × Coins n) :=
  accept (price z.2.1) z.1.val z.2.2

theorem approve_cost :
    ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {n s : ℕ},
      width A+3+n < 2^s →
      Computes (approve (A:=A) (s:=s) (n:=n)) (c*(width A+n+s+1)) (c*(s+1)) := by
  obtain ⟨a,ha⟩ := collect_cost
  obtain ⟨b,hb⟩ := count_cost
  obtain ⟨c,hc⟩ := cond_cost
  obtain ⟨d,hd⟩ := Local.of_fun (fun z : Word 3 × Bool => decide (z.1 ≠ 0) && z.2)
  refine ⟨a+4*b+c+d+50,fun A _ _ _ n s he => ?_⟩
  let V := A × Word 3 × Fresh n
  have hh : width V = width A+3+n := by simp [V,Fresh,width_array,add_assoc]
  have h₀ := ((ha A n).seq (hb V s)).onSecond (Word s)
  have h₁ := (h₀.fork (Pick.fst (Word s) (A × Coins n)).compute).seq (hc s)
  have h₂ := ((Pick.fst (Word 3) (Fresh n)).compute.onSecond A).onSecond (Word s)
  apply (((h₂.fork h₁).seq hd).change ?_).mono
  · rw [hh,width_word,width_word]
    ring_nf; omega
  · have hl := Nat.mul_le_mul_left a
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show n ≤ 2^s by omega))
    have hr := Nat.mul_le_mul_left b
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (show width V ≤ 2^s by omega))
    ring_nf at hl hr ⊢
    omega
  · intro x
    have hu : price (collect x.2) < 2^s := (price_le _).trans_lt (by rwa [hh])
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,cond,ZMod.val_natCast_of_lt hu,amount,approve,accept,decide_eq_true_eq]

end HexagonV2.Pay
