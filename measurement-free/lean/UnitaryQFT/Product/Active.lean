import UnitaryQFT.Product.Overload
import Mathlib.Data.ZMod.ValMinAbs

/-! Cyclic positions in Appendix H. Magnitudes are in units of 1/M.
D is the reciprocal of the activity threshold. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset
variable {M p D R : ℕ} [NeZero M] [NeZero p] {I C : Type}

def mag (x : ZMod M) := x.valMinAbs.natAbs

omit [NeZero M] in
@[simp] theorem mag_neg (x : ZMod M) : mag (-x) = mag x := ZMod.natAbs_valMinAbs_neg x

omit [NeZero M] in
@[simp] theorem mag_zero : mag (0 : ZMod M) = 0 := by simp [mag,ZMod.valMinAbs_zero]

omit [NeZero M] in
theorem mag_add (x y : ZMod M) : mag (x+y) ≤ mag x + mag y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

omit [NeZero M] in
theorem mag_sum (s : Finset I) (f : I → ZMod M) : mag (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mag (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    rw [sum_insert h,sum_insert h]
    exact (mag_add _ _).trans (Nat.add_le_add_left ih _)

theorem mag_double (x : ZMod M) (h : 4*mag x < M) : mag (2*x) = 2*mag x := by
  unfold mag at *
  have he : (2*x).valMinAbs = 2*x.valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨by simp,?_,?_⟩ <;> omega
  rw [he,Int.natAbs_mul]
  rfl

def rot (j : ZMod p) (x : ZMod M) := 2^j.val * x

omit [NeZero M] in
theorem rot_add (hp : M+1 = 2^p) (i j : ZMod p) (x : ZMod M) :
    rot (i+j) x = 2^i.val * rot j x := by
  have he : (2:ZMod M)^p = 1 := by
    have e := congrArg (fun n : ℕ => (n : ZMod M)) hp
    simpa [ZMod.natCast_self] using e.symm
  unfold rot
  rw [ZMod.val_add,← mul_assoc,← pow_add]
  have e : (2:ZMod M)^(i.val + j.val) = 2^((i.val + j.val) % p) := by
    conv_lhs => rw [← Nat.mod_add_div (i.val+j.val) p,pow_add,pow_mul,he,one_pow,mul_one]
  rw [e]

theorem rot_succ (hp : M+1 = 2^p) (j : ZMod p) (x : ZMod M) :
    rot (j+1) x = 2 * rot j x := by
  rw [add_comm,rot_add hp]
  by_cases h : p = 1
  · subst p
    have : M = 1 := by norm_num at hp; omega
    subst M
    exact Subsingleton.elim _ _
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by have := NeZero.pos p; omega),pow_one]

/-- Every active position reaches a large position within R doublings. -/
theorem reaches (hp : M+1 = 2^p) (x : ZMod M) (j : ZMod p)
    {A : ℕ} (hA : 4 ≤ A) (h : M ≤ A*2^R*mag (rot j x)) :
    ∃ k ≤ R, M ≤ A*mag (rot (j+(k:ZMod p)) x) := by
  induction R generalizing j with
  | zero => exact ⟨0,le_rfl,by simpa using h⟩
  | succ R ih =>
    by_cases hj : M ≤ A*mag (rot j x)
    · exact ⟨0,Nat.zero_le _,by simpa⟩
    obtain ⟨k,hk,hk'⟩ := ih (j+1) (by
      rw [rot_succ hp,mag_double _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ hA) (lt_of_not_ge hj))]
      rw [pow_succ] at h
      simpa only [mul_assoc] using h)
    exact ⟨k+1,by omega,by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,add_comm (1:ZMod p)] using hk'⟩

open scoped Classical
def active (p D : ℕ) [NeZero p] [Fintype I] (x : Grid M (I × C)) : Finset (I × ZMod p) :=
  univ.filter fun ij => ∃ c, M ≤ D * mag (rot ij.2 (x (ij.1,c)))

variable [Fintype I]
def weight (p D : ℕ) [NeZero p] (x : Grid M (I × C)) := (active p D x).card

omit [NeZero M] in
@[simp] theorem mem_active (x : Grid M (I × C)) (u : I × ZMod p) :
    u ∈ active p D x ↔ ∃ c, M ≤ D * mag (rot u.2 (x (u.1,c))) := by simp [active]

@[simp] theorem weight_zero : weight p D (0 : Grid M (I × C)) = 0 := by
  simp [weight,active,rot,NeZero.pos M |>.ne']

omit [NeZero M] in
@[simp] theorem weight_neg (x : Grid M (I × C)) : weight p D (-x) = weight p D x := by
  simp [weight,active,rot]

theorem weight_faithful (hp : M+1 = 2^p) (hD : 4 ≤ D)
    (x : Grid M (I × C)) (h : weight p D x = 0) : x = 0 := by
  rw [weight,Finset.card_eq_zero] at h
  funext ⟨i,c⟩
  by_contra hn
  have hm : 0 < mag (x (i,c)) := by simpa [mag,ZMod.valMinAbs_eq_zero] using hn
  obtain ⟨k,_,hk⟩ := reaches hp (x (i,c)) 0 (R := p) hD (by
    simp only [rot,ZMod.val_zero,pow_zero,one_mul,← hp]
    exact (show M ≤ D*(M+1) by nlinarith).trans (Nat.le_mul_of_pos_right _ hm))
  have he : (i,0+(k:ZMod p)) ∈ active p D x := (mem_active _ _).mpr ⟨c,hk⟩
  simp [h] at he

theorem charge (hp : M+1 = 2^p) {A : ℕ} (hA : 4 ≤ A)
    (h : D ≤ A*2^R) (x : Grid M (I × C)) :
    weight p D x ≤ (R+1)*weight p A x := by
  let f (z : Fin (R+1) × (I × ZMod p)) := (z.2.1,z.2.2-(z.1.val:ZMod p))
  have he : active p D x ⊆ (univ ×ˢ active p A x).image f := by
    intro u hu
    obtain ⟨c,hc⟩ := (mem_active _ _).mp hu
    obtain ⟨k,hk,hl⟩ := reaches hp _ _ hA (hc.trans (Nat.mul_le_mul_right _ h))
    exact mem_image.mpr ⟨(⟨k,by omega⟩,(u.1,u.2+(k:ZMod p))),mem_product.mpr
      ⟨mem_univ _,(mem_active _ _).mpr ⟨c,hl⟩⟩,by simp [f]⟩
  simpa only [weight,card_product,card_univ,Fintype.card_fin] using
    (Finset.card_le_card he).trans card_image_le

end UnitaryQFT.Product.Cyclic
