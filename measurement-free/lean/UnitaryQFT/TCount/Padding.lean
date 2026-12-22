import UnitaryQFT.TCount.Witness
import UnitaryQFT.TCount.Protocol

/-! Extend the four-qubit certificate to any number of wires. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {a b n : ℕ}

def productKet (u : Ket (Word a)) (v : Ket (Word b)) : Ket (Word (a+b)) :=
  fun x => u ((joinEquiv a b).symm x).1 * v ((joinEquiv a b).symm x).2

@[simp] theorem prod_apply (u : Ket (Word a)) (v : Ket (Word b)) (x : Word a) (y : Word b) :
    productKet u v (joinWord x y) = u x * v y := by
  change productKet u v (joinEquiv a b (x,y)) = _
  rw [productKet,Equiv.symm_apply_apply]

theorem prod_len (u : Ket (Word a)) (v : Ket (Word b)) :
    len (productKet u v)^2 = len u^2 * len v^2 := by
  rw [len_sq,← Equiv.sum_comp (joinEquiv a b),Fintype.sum_prod_type,len_sq,len_sq,sum_mul]
  simp only [join_apply,prod_apply,norm_mul,mul_pow,mul_sum]

/-- The order on the high and low bits is opposite to the index order.
Using the bit bijection avoids identifying a+b and b+a by definitional equality. -/
def splitAxis (a b : ℕ) : ((Fin a → Axis) × (Fin b → Axis)) ≃ (Fin (a+b) → Axis) :=
  (Equiv.prodComm _ _).trans ((Fin.appendEquiv b a).trans
    (Equiv.arrowCongr (finCongr (Nat.add_comm b a)) (Equiv.refl _)))

theorem word_prod (j : Fin a → Axis) (k : Fin b → Axis)
    (x y : Word a) (r s : Word b) :
    (words (a+b)).op (splitAxis a b (j,k)) (joinWord x r) (joinWord y s) =
      (words a).op j x y * (words b).op k r s := by
  let e := finCongr (Nat.add_comm b a)
  have he (l : Fin (b+a)) : splitAxis a b (j,k) (e l) = Fin.append k j l := by
    change Fin.append k j (e.symm (e l)) = _
    rw [Equiv.symm_apply_apply]
  have low (x : Word a) (r : Word b) (l : Fin b) :
      bit (joinWord x r) (e (Fin.castAdd a l)) = bit r l := by
    have h := Nat.testBit_mod_two_pow (joinWord x r).val b l.val
    rw [join_low,decide_eq_true l.isLt,Bool.true_and] at h
    exact h.symm
  have high (x : Word a) (r : Word b) (l : Fin a) :
      bit (joinWord x r) (e (Fin.natAdd b l)) = bit x l := by
    change (joinWord x r).val.testBit (b + l.val) = _
    rw [Nat.add_comm b l.val,← Nat.testBit_div_two_pow,join_high]; rfl
  rw [word_apply,← Equiv.prod_comp e,Fin.prod_univ_add]
  simp only [he,Fin.append_left,Fin.append_right,low,high,word_apply,mul_comm]

theorem prod_r (u : Ket (Word a)) (v : Ket (Word b))
    (j : Fin a → Axis) (k : Fin b → Axis) :
    (words (a+b)).r (productKet u v) (splitAxis a b (j,k)) =
      (words a).r u j * (words b).r v k := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,Frame.cr,Frame.cr,Frame.cr,ev_sum,ev_sum,ev_sum,
    ← Equiv.sum_comp (joinEquiv a b),Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl; intro x _
  rw [sum_mul,sum_comm,← Equiv.sum_comp (joinEquiv a b),Fintype.sum_prod_type]
  apply sum_congr rfl; intro y _
  rw [sum_comm,mul_sum]
  apply sum_congr rfl; intro r _
  rw [mul_sum]
  apply sum_congr rfl; intro s _
  simp only [join_apply,prod_apply,word_prod,map_mul]; ring

theorem prod_stable {u : Ket (Word a)} {v : Ket (Word b)}
    (hu : (words a).Stable u) (hv : (words b).Stable v) :
    (words (a+b)).Stable (productKet u v) := by
  intro l
  obtain ⟨⟨j,k⟩,rfl⟩ := (splitAxis a b).surjective l
  rw [prod_r,prod_len]
  rcases hu j with h|h|h <;> rcases hv k with e|e|e <;> simp [h,e]

theorem prod_hits (u v : Ket (Word a)) (w z : Ket (Word b)) :
    hits (productKet u w) (productKet v z) = hits u v * hits w z := by
  have he : star (productKet u w) ⬝ᵥ productKet v z =
      (star u ⬝ᵥ v) * (star w ⬝ᵥ z) := by
    rw [dotProduct,← Equiv.sum_comp (joinEquiv a b),Fintype.sum_prod_type,dotProduct,
      dotProduct,sum_mul]
    apply sum_congr rfl; intro x _
    rw [mul_sum]
    apply sum_congr rfl; intro y _
    simp only [Pi.star_apply,Complex.star_def,join_apply,prod_apply,map_mul]; ring
  rw [hits,he,norm_mul,mul_pow]; rfl

theorem padded_qft (m : ℕ) (u : Ket (Word 4)) (z : Word (4+m)) :
    (qft (4+m) *ᵥ productKet u (basis (0:Word m))) z =
      sc m * (qft 4 *ᵥ u) (z.val : Word 4) := by
  have he (x : Word 4) : χ (joinWord x (0:Word m) * z) = χ (x * (z.val : Word 4)) := by
    have hh := χ_scaled (show 4 ≤ 4+m by omega) (x.val*z.val)
    rw [scaled,Nat.add_sub_cancel_left,Nat.cast_mul,ZMod.natCast_zmod_val,Nat.cast_mul,
      ZMod.natCast_zmod_val] at hh
    rw [← hh]
    congr 1; simp [joinWord]; ring
  rw [mulVec,dotProduct,← Equiv.sum_comp (joinEquiv 4 m),Fintype.sum_prod_type,
    mulVec,dotProduct,mul_sum]
  apply sum_congr rfl; intro x _
  simp [basis,Pi.single_apply,he,qft_apply,sc_add]
  ring

theorem padded_input (hn : 4 ≤ n) :
    ∃ v : Ket (Word n), (words n).Stable v ∧ len v = 1 ∧
      ∀ z, (qft n *ᵥ v) z = sc (n-4) * (qft 4 *ᵥ Four.u) (z.val : Word 4) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=4+m := ⟨n-4,by omega⟩
  refine ⟨productKet Four.u (basis (0:Word m)), prod_stable Four.stable_u (basis_stable _),?_,?_⟩
  · apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
    rw [prod_len,Four.norm_u,len_basis]; norm_num
  · simpa only [Nat.add_sub_cancel_left] using padded_qft m Four.u

theorem plus_r (j : Fin n → Axis) :
    (words n).r (plus n) j = 0 ∨ (words n).r (plus n) j = 1 := by
  rw [← qft_zero]
  change (words n).r (column 0) j = 0 ∨ (words n).r (column 0) j = 1
  rw [col_r]
  by_cases h : ∀ i, valAt (χ ((0:Word n)*2^i.val)) (j i) = 1
  · right; exact prod_eq_one fun i _ => h i
  left
  obtain ⟨i,hi⟩ := not_forall.mp h
  apply prod_eq_zero (mem_univ i)
  have he (k : Axis) : valAt 1 k = 1 ∨ valAt 1 k = 0 := by
    rcases k with ⟨a,b⟩; cases a <;> cases b <;> simp [valAt]
  rw [zero_mul,χ_zero] at hi ⊢
  exact (he _).resolve_left hi

theorem witness_excess (m : ℕ) :
    (∑ j, max 0 (|(words (m+4)).r (productKet (plus m) Four.w) j|-120))
      = (Fintype.card (Word (m+4)):ℝ) * 29 := by
  rw [← Equiv.sum_comp (splitAxis m 4),Fintype.sum_prod_type]
  calc
    _ = ∑ j, (words m).r (plus m) j ^2 * 464 := by
      apply sum_congr rfl; intro j _
      simp only [prod_r]
      rcases plus_r j with he|he
      · simp [he]
      · simpa [he] using Four.excess_w
    _ = _ := by
      rw [← sum_mul,Frame.parseval,len_plus,card_word,card_word]
      push_cast; rw [pow_add]; ring

/-- This is a joint test. Its padding is the pure plus state, so the
same separating gap works for every width. -/
theorem witness (hn : 4 ≤ n) :
    ∃ v w : Ket (Word n), (words n).Stable v ∧ len v = 1 ∧ len w^2 = 312 ∧
      611/2 < hits w (qft n *ᵥ v) ∧
      ∑ j, max 0 (|(words n).r w j|-120) = (Fintype.card (Word n):ℝ)*29 := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  obtain ⟨v,hv,hl,he⟩ := padded_input hn
  refine ⟨v,productKet (plus m) Four.w,hv,hl,?_,?_,witness_excess m⟩
  · rw [prod_len,len_plus,Four.norm_w]; norm_num
  have ht : qft (m+4) *ᵥ v = productKet (plus m) (qft 4 *ᵥ Four.u) := by
    funext y
    obtain ⟨⟨x,z⟩,rfl⟩ := (joinEquiv m 4).surjective y
    have h : ((joinWord x z).val : Word 4) = z :=
      ZMod.val_injective _ ((ZMod.val_natCast _ _).trans (join_low _ _))
    rw [join_apply,he,h,prod_apply,Nat.add_sub_cancel]; rfl
  rw [ht,prod_hits]
  have hp : hits (plus m) (plus m) = 1 := by
    simp [hits,← len_sq_complex,len_plus]
  rw [hp,one_mul]; exact Four.ideal
