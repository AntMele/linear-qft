import UnitaryQFT.Product.Tests
import UnitaryQFT.Encoding.SparseBound

/-! Counting the surviving frequencies in Appendix G. Instead of the
ordinary leading bit and transitions, encode whether the centered
representative wraps under doubling, and in which direction.
A wrap can occur only at an active position. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset
open scoped Classical
variable {M p D t n k : ℕ} [NeZero M] [NeZero p] {I C : Type} [Fintype I] [Fintype C]

def spill (x : ZMod M) := 2*x.valMinAbs - (2*x).valMinAbs

theorem spill_zero (x : ZMod M) (h : 4*mag x < M) : spill x = 0 := by
  unfold mag at h
  have he : (2*x).valMinAbs = 2*x.valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨by simp,?_,?_⟩ <;> omega
  simp [spill,he]

theorem spill_values (x : ZMod M) :
    spill x = -(M:ℤ) ∨ spill x = 0 ∨ spill x = M := by
  have ha := x.valMinAbs_mem_Ioc
  have he := (2*x).valMinAbs_mem_Ioc
  have hd : (M : ℤ) ∣ spill x := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [spill]
  obtain ⟨a,ha'⟩ := hd
  have hb : -2*(M:ℤ) < spill x ∧ spill x < 2*(M:ℤ) := by
    unfold spill
    rw [Set.mem_Ioc] at ha he
    omega
  have hm := NeZero.pos M
  have hg : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra! h
      nlinarith
    · by_contra! h
      nlinarith
  rw [ha']
  obtain ⟨hl,hu⟩ := hg
  interval_cases a <;> simp

theorem spill_injective (hp : M+1 = 2^p) (x y : ZMod M)
    (h : ∀ j : ZMod p, spill (rot j x) = spill (rot j y)) : x = y := by
  have hs (a : ℕ) :
      (rot (a:ZMod p) x).valMinAbs - (rot (a:ZMod p) y).valMinAbs =
        2^a * (x.valMinAbs - y.valMinAbs) := by
    induction a with
    | zero => simp [rot]
    | succ a ih =>
      have he := h a
      unfold spill at he
      rw [Nat.cast_succ,rot_succ hp,rot_succ hp,pow_succ]
      linarith
  have he := hs p
  simp only [ZMod.natCast_self,rot,ZMod.val_zero,pow_zero,one_mul] at he
  have hM : (2:ℤ)^p = M+1 := by exact_mod_cast hp.symm
  have hm := NeZero.pos M
  rw [hM] at he
  apply ZMod.injective_valMinAbs
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (M:ℤ)*(x.valMinAbs-y.valMinAbs) = 0 by linarith)).resolve_left
  positivity

def spikes (p : ℕ) [NeZero p] (x : Grid M (I × C)) :
    Finset ((I × ZMod p) × C × Bool) :=
  univ.filter fun z =>
    let a := spill (block x z.1 z.2.1)
    if z.2.2 then 0 < a else a < 0

theorem spikes_injective (hp : M+1 = 2^p) :
    Function.Injective (spikes p (M := M) (I := I) (C := C)) := by
  intro x y he
  funext u
  refine spill_injective hp _ _ fun j => ?_
  have h (b : Bool) := Finset.ext_iff.mp he ((u.1,j),u.2,b)
  have hh := h true
  have hl := h false
  simp only [spikes,mem_filter,mem_univ,true_and,block,Prod.mk.eta,ite_true,
    Bool.false_eq_true,ite_false] at hh hl
  have hx := spill_values (rot j (x u))
  have hy := spill_values (rot j (y u))
  omega

theorem spikes_sparse (hD : 4 ≤ D) (x : Grid M (I × C)) :
    (spikes p x).card ≤ weight p D x * (Fintype.card C*2) := by
  have h : spikes p x ⊆ active p D x ×ˢ (univ : Finset (C × Bool)) := by
    rintro ⟨u,c,b⟩ h
    apply mem_product.mpr
    refine ⟨(mem_active _ _).mpr ⟨c,?_⟩,mem_univ _⟩
    by_contra! he
    have hz := spill_zero _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ hD) he)
    cases b <;> simp [spikes,block,hz] at h
  simpa only [card_product,card_univ,Fintype.card_prod,Fintype.card_bool,weight] using card_le_card h

/-- A small first-axis support keeps the second truncation error small.
The parameter k can be any positive constant. -/
theorem frequency_count (hp : M+1 = 2^p) (hD : 4 ≤ D) (hk : 0 < k)
    (hn : Fintype.card I * p * (Fintype.card C*2) ≤ n*k)
    (S : Finset (Grid M (I × C))) (hs : ∀ x ∈ S, weight p D x ≤ t) :
    S.card ≤ 2^(n+k*(t*(Fintype.card C*2))) := by
  have hi : S.image (spikes p) ⊆ Encoding.small (t*(Fintype.card C*2)) univ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (spikes_sparse hD x).trans (Nat.mul_le_mul_right _ (hs _ hx))⟩
  rw [← card_image_of_injective S (spikes_injective hp)]
  exact (card_le_card hi).trans (Encoding.small_bound hk _ n (by simpa))

end UnitaryQFT.Product.Cyclic
