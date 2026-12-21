import UnitaryQFT.Product.DigitTrial
import UnitaryQFT.Product.DigitFlags

/-! The Boolean circuit accepts precisely the sampled terms. In particular,
its degree-zero branch ignores the label registers entirely. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset Encoding
open scoped Real Classical
variable {s p q : ℕ}

private theorem good_iff (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (j : Terms s p q) (z : Packed s q × Coins s q)
    (hz : Encodes (some j) z.1) (hj : 0 < j.1.val) :
    good p z = true ↔ trial j z.2 := by
  obtain ⟨he,hc⟩ := ticketInfo_eq hp hq hs hz hj
  simp only [good,hz.1,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq,
    chargePower,hz.2.1,he,hc,trial,trialPower,and_assoc]

theorem send_encodes (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (z : Packed s q × Coins s q) :
    Encodes (pick (trial (p:=p)) z) (send p z) := by
  have h₀ : 0 < q := by rw [hq,paperWidth]; positivity
  have h := picked hp h₀ hs (trial (p:=p)) z
  cases hu : pick (trial (p:=p)) z with
  | none =>
    change good p z = false
    by_contra hbad
    have hg : good p z = true := by simpa using hbad
    cases hz : z.1.1 with
    | false =>
      let j : Terms s p q := ⟨⟨0,Nat.succ_pos _⟩,Fin.elim0⟩
      have ha : allocated j z.1 := by simpa [allocated,j] using hz
      have := (h j).mpr ⟨ha,trial_zero j rfl _⟩
      simp [hu] at this
    | true =>
      have hv : (ticketInfo p z.1).1 = true := by
        simp only [good,hz,↓reduceIte,Bool.and_eq_true] at hg
        exact hg.1.1
      obtain ⟨j,hj,hk,_⟩ := ticketInfo_sound p z.1 hz hv
      have ha : allocated j z.1 := by simpa [allocated,hk.ne'] using hj
      have := (h j).mpr ⟨ha,(good_iff hp hq hs j z hj hk).mp hg⟩
      simp [hu] at this
  | some j =>
    obtain ⟨ha,ht⟩ := (h j).mp hu
    rcases Nat.eq_zero_or_pos j.1.val with hk|hk
    · have hfalse : z.1.1 = false := by simpa [allocated,hk] using ha
      refine ⟨by simp [send,good,hfalse],by simp [send,hfalse,hk],?_⟩
      intro i
      exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt hk))
    · have he : Encodes (some j) z.1 := by simpa [allocated,hk.ne'] using ha
      exact ⟨(good_iff hp hq hs j z he hk).mpr ht,
        by simpa [send,he.1] using he.2.1,he.2.2⟩

theorem coin_width (hq : q = paperWidth s) (h₀ : 4 ≤ q) (hs : 8*q ≤ s) :
    width (Packed s q × Coins s q) ≤ 200*s := by
  have hb := label_budget (R:=Fin (degree s q)) hq (by rw [Fintype.card_fin])
  have hl := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans
    ((paper_width_bounds (by omega : 1 ≤ s)).2.2.1.trans_eq hq.symm)
  simp only [Packed,Positions,Digits,Coins,Padded,width_prod,width_word,width_array,
    width_bool,Fintype.card_fin,mul_add,mul_one] at hb ⊢
  omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
