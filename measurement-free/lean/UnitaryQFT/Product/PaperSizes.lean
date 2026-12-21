import UnitaryQFT.Product.DyadicSizes

/-! The chunk length of Appendix G is the first power of two at least
⌈log₂(2s)⌉⁴. This supplies the logarithmic factors needed for routing
the selected bits in Appendix K. The array still has linear size. -/
namespace UnitaryQFT.Product.Cyclic.Fixed
open Filter

def logSize (s : ℕ) := Nat.clog 2 (2*s)
def paperWidth (s : ℕ) := 2 ^ Nat.clog 2 ((logSize s)^4)

theorem paper_width_bounds {s : ℕ} (hs : 1 ≤ s) :
    (Nat.log 2 s + 1) ≤ logSize s ∧ logSize s ≤ Nat.log 2 s + 2 ∧
    logSize s ^ 4 ≤ paperWidth s ∧ paperWidth s ≤ 2 * logSize s ^ 4 ∧
    logSize s ^ 3 ≤ paperWidth s ∧ s ≤ 2^paperWidth s := by
  have hp : 0 < logSize s := Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hlo : Nat.log 2 s < logSize s :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      ((Nat.pow_log_le_self _ (by omega : s ≠ 0)).trans_lt (by omega))
  have hhi : logSize s ≤ Nat.log 2 s + 2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [show Nat.log 2 s + 2 = Nat.log 2 s + 1 + 1 by rfl, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
  have hw : logSize s ^ 4 ≤ paperWidth s := Nat.le_pow_clog (by decide) _
  have hu : paperWidth s ≤ 2 * logSize s ^ 4 := by
    rcases eq_or_lt_of_le (show 1 ≤ logSize s ^ 4 by exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne')) with h|h
    · simp [paperWidth, ← h]
    have h₁ := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
    have h₂ : paperWidth s ≤ 2^((Nat.clog 2 (logSize s ^ 4)).pred+1) :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.pred_eq_sub_one]; omega)
    rw [pow_succ] at h₂
    omega
  have hl := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans hw
  exact ⟨hlo,hhi,hw,hu,(Nat.pow_le_pow_right hp (by decide : 3 ≤ 4)).trans hw,
    (show s ≤ 2*s by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) hl))⟩

private theorem power32 {t : ℕ} (ht : 1024 ≤ t) : (t+2)^32 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => rw [show (1024:ℕ) = 32*32 by decide, pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  | succ t ht ih =>
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 1024^32)
    calc
      _ = (1024*(t+1+2))^32 := (mul_pow ..).symm
      _ ≤ (1025*(t+2))^32 := Nat.pow_le_pow_left (by omega) _
      _ ≤ 1025^32 * 2^t := by rw [mul_pow]; exact Nat.mul_le_mul_left _ ih
      _ ≤ (1024^32 * 2) * 2^t :=
        Nat.mul_le_mul_right _ (by decide : 1025^32 ≤ 1024^32 * 2)
      _ = _ := by rw [pow_succ]; ring

theorem paper_growth (A : ℕ) :
    ∀ᶠ s : ℕ in atTop, A * (Nat.log 2 s + 2)^16 < s := by
  refine (eventually_ge_atTop (2^(1024+2*Nat.clog 2 A) : ℕ)).mono fun s hs => ?_
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hs
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  let t := Nat.log 2 s
  have hu : A^2 < 2^t := by
    calc
      _ ≤ (2^Nat.clog 2 A)^2 := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
      _ < _ := by
        rw [← pow_mul]
        exact Nat.pow_lt_pow_right (by decide) (by unfold t; omega)
  apply lt_of_lt_of_le _ (Nat.pow_log_le_self 2 hp.ne')
  by_contra! hle
  have hlt : (A*(t+2)^16)^2 < (2^t)^2 := by
    rw [mul_pow,← pow_mul, sq (2^t)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left (A^2)
      (power32 (t := t) (by unfold t; omega))) (Nat.mul_lt_mul_of_pos_right hu (by positivity))
  exact hlt.not_ge (Nat.pow_le_pow_left hle 2)

theorem paper_sizes (k : ℕ) {C : Type} [Fintype C] (hc : 0 < Fintype.card C) :
    ∀ᶠ s : ℕ in atTop, ∃ p q a j z : ℕ,
      q = paperWidth s ∧ p = 8*q ∧ p ≤ s ∧ logSize s ^ 3 ≤ q ∧ s ≤ 2^q ∧
      4 ≤ q ∧ a = 2^z * (2^k)^2 ∧ p ≤ 2^(2*a) ∧ 4*a*p < 2^j ∧
      4*columns (span a j) C ≤ 2^p ∧
      9*((s+q-1)/q) ≤ span a j * Fintype.card C ∧
      400*s ≤ bits p a j C ∧ bits p a j C < 800*s := by
  let A := 4*Fintype.card C*(4*(16*(2^k)^2)*16)^2
  filter_upwards [paper_growth A,paper_growth 16,eventually_ge_atTop (8:ℕ)] with s hA hB hs
  let q := paperWidth s
  let p := 8*q
  have hq : 0 < q := by unfold q paperWidth; positivity
  obtain ⟨hl,hu,hlq,huq,hcube,hpow⟩ := paper_width_bounds (show 1 ≤ s by omega)
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^3 ≤ s by omega)
  have hq' := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans hlq
  have hpl : 8*(Nat.log 2 s + 1) ≤ p := Nat.mul_le_mul_left _ (hl.trans hq')
  have hpu : p ≤ 16*(Nat.log 2 s+2)^4 := by
    have hy := huq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 4))
    unfold p q; omega
  have hps : p ≤ s := hpu.trans ((Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 16))).trans hB.le)
  obtain ⟨a,z,he,hm,ha,_,_⟩ := rounded_base (p := p) (by omega) k
  have hx : 4*Fintype.card C*(4*a*p)^2 < 400*s := by
    refine lt_of_le_of_lt ?_ (hA.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
    calc
      _ ≤ 4*Fintype.card C*(4*((16*(Nat.log 2 s+2)^4)*(2^k)^2)*(16*(Nat.log 2 s+2)^4))^2 := by
        have h₃ := ha.trans (Nat.mul_le_mul_right ((2^k)^2) hpu)
        gcongr
      _ = _ := by unfold A; ring
  have hap : 0 < a := by rw [he]; positivity
  have hpp : 0 < p := by omega
  have room : 2400*s ≤ p*2^p := by
    calc
      _ ≤ 2^12 * 2^(Nat.log 2 s + 1) := Nat.mul_le_mul (by decide)
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
      _ ≤ 2^p := by
        rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hpp
  obtain ⟨j,h₃,h₄,h₅,h₆⟩ := dimensions hap hpp hc hx room
  exact ⟨p,q,a,j,z,rfl,rfl,hps,hcube,hpow,by unfold q;omega,he,hm,h₅,h₆,
    enough_pairs (q := q) le_rfl hps hpp h₃,h₃,h₄⟩

end UnitaryQFT.Product.Cyclic.Fixed
