import UnitaryQFT.Product.Frequencies

/-! Explicit simultaneous choices for all numerical restrictions of the
cyclic tests. k is log₂ b. The mixing allowance k² absorbs any fixed
multiple of log b, and the denominator of the sparse budget depends only
on the fixed degree and mixing allowance. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix Filter
open scoped Classical
variable {M p b D R T g t k : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

def penalty (b R T g : ℕ) :=
  (2*b^2 + 8*(T^2+20*g^2*b^2))*(1+4*b*(R+1))

theorem ports_card (b : ℕ) : Fintype.card (Ports b) = b^2 + 4*b := by
  rw [Fintype.card_sigma,Fin.sum_univ_succ]
  simp [degree]

theorem available_scale : ∀ᶠ k : ℕ in atTop, 1048576 ≤ k ∧ k^12 ≤ 2^k := by
  have he := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 12
    (by norm_num : (1:ℝ) < 2)).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [eventually_ge_atTop 1048576,he] with k hk h
  refine ⟨hk,?_⟩
  simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (k:ℝ)^12),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^k),one_mul] at h
  exact_mod_cast h

private theorem scale_aux (hk : 1048576 ≤ k) (hb : k^12 ≤ b)
    (hg : g ≤ k^2) :
    12800*(10*k+1)*g^4 ≤ ((2*k)^6)^2 ∧
    16*(10*k+1)*(640*(10*k+1)*g^2) ≤ b := by
  have hk' : 1 ≤ k := by omega
  have h : 10*k+1 ≤ 11*k := by omega
  constructor
  · have hh := Nat.mul_le_mul (Nat.mul_le_mul_left 12800 h) (Nat.pow_le_pow_left hg 4)
    apply hh.trans
    have hu := Nat.mul_le_mul_right (k^9) hk
    have hq := Nat.pow_le_pow_right hk' (show 10 ≤ 12 by decide)
    nlinarith only [hu,hq,Nat.zero_le (k^9)]
  · apply le_trans _ hb
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 16 h)
      (Nat.mul_le_mul (Nat.mul_le_mul_left 640 h) (Nat.pow_le_pow_left hg 2))).trans
    have hu := Nat.mul_le_mul_right (k^6) (Nat.pow_le_pow_left hk 2)
    have hq := Nat.pow_le_pow_right hk' (show 8 ≤ 12 by decide)
    nlinarith only [hu,hq,Nat.zero_le (k^6)]

theorem flexible (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ b) (hupp : b ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (hn : 0 < Fintype.card (I × ZMod p))
    (ht : penalty b (10*k) ((2*k)^6) g * t ≤ Fintype.card (I × ZMod p))
    (H : Net p b I C) (hm : H.Mix g) (hs : H.Sends M) (hr : H.Detects M ((2*k)^6))
    (hs' : H.rev.Sends M) (hr' : H.rev.Detects M ((2*k)^6)) :
    H.Valid M (b^10) (10*k) ((2*k)^6) g t := by
  let T := (2*k)^6
  have hk' : 1 ≤ k := by omega
  have ht' : 0 < T := by unfold T; positivity
  have hc' : Fintype.card C ≤ b := by
    refine le_trans ?_ hb
    rw [hc]
    nlinarith only [Nat.mul_le_mul_right (k^10) (Nat.pow_le_pow_left hk 2),Nat.zero_le (k^10)]
  have he : 1048576 ≤ b := hk.trans ((Nat.le_self_pow (by decide : 12 ≠ 0) k).trans hb)
  obtain ⟨hu,hd⟩ := scale_aux hk hb hg
  have hm' : 8192*((b^2+4*b)*Fintype.card C+1) ≤ b^10 := by
    apply le_trans _ (Nat.pow_le_pow_right (show 1 ≤ b by omega) (show 4 ≤ 10 by decide))
    apply Nat.le_trans (Nat.mul_le_mul_left 8192 (Nat.add_le_add_right
      (Nat.mul_le_mul_left (b^2+4*b) hc') 1))
    nlinarith only [Nat.mul_le_mul_right (b^3) he,
      Nat.pow_le_pow_right (show 1 ≤ b by omega) (show 2 ≤ 3 by decide),
      Nat.one_le_pow 3 b (by omega)]
  refine ⟨hp,?_,by positivity,ht',hn,?_,?_,hu,?_,?_,?_,hd,hm,hs,hr,hs',hr'⟩
  · exact (show 4 ≤ b by omega).trans (Nat.le_self_pow (by decide) b)
  · apply le_trans _ (Nat.le_mul_of_pos_left _ ht')
    apply le_trans _ ht
    unfold penalty
    conv_rhs => rw [mul_assoc,add_mul]
    apply le_trans _ (Nat.le_add_right _ _)
    exact le_of_eq (by ring)
  · apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.pow_pos ht'))
    apply le_trans _ ht
    unfold penalty
    conv_rhs => rw [mul_assoc,add_mul]
    apply le_trans _ (Nat.le_add_left _ _)
    exact le_of_eq (by ring)
  · rw [mul_comm 10,pow_mul]
    exact le_trans (Nat.pow_le_pow_left hupp _) (Nat.le_mul_of_pos_left _ (by decide))
  · rw [ports_card]
    exact hm'
  · rw [mul_comm 10,pow_mul]
    apply le_trans _ (Nat.pow_le_pow_left hupp 10)
    apply le_trans _ hm'
    nlinarith only [Nat.zero_le (b^2*Fintype.card C),Nat.zero_le (b*Fintype.card C)]

theorem scale (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (hn : 0 < Fintype.card (I × ZMod p))
    (ht : penalty (2^k) (10*k) ((2*k)^6) g * t ≤ Fintype.card (I × ZMod p))
    (H : Net p (2^k) I C) (hm : H.Mix g) (hs : H.Sends M) (hr : H.Detects M ((2*k)^6))
    (hs' : H.rev.Sends M) (hr' : H.rev.Detects M ((2*k)^6)) :
    H.Valid M ((2^k)^10) (10*k) ((2*k)^6) g t := by
  exact flexible hp hk hb le_rfl hg hc hn ht H hm hs hr hs' hr'

end UnitaryQFT.Product.Cyclic.Net
