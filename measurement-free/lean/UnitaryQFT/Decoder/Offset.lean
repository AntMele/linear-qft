import UnitaryQFT.Decoder.Model

/-! Encoding a bucket address by grouping its bits into consecutive bytes.
The first byte weights the coefficient of degree one. -/
noncomputable section
namespace UnitaryQFT.Voting
open Decoder Polynomial Finset
variable {t : ℕ}

def partner (i : Color) (n : ℕ) : Color :=
  i.succAbove ⟨(n-1)%8, Nat.mod_lt _ (by decide)⟩

theorem partner_ne (i : Color) (n : ℕ) : i ≠ partner i n :=
  (Fin.succAbove_ne _ _).symm

theorem partner_cycle (i : Color) (n : ℕ) (hn : 0 < n) :
    partner i (n+8) = partner i n := by
  unfold partner
  congr 2
  omega

def byteEquiv : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] ColorField :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_pi, Fintype.card_fin, GaloisField.finrank 2 (n:=8) (by decide)])

def addressByte (x : AddressBits t) (n : ℕ) (i : Fin 8) : ZMod 2 :=
  if h : 8*n+i.val < 8*t then x ⟨8*n+i.val,h⟩ else 0

def offset (α : Color → ColorField) (c : Color) (x : AddressBits t) : Polynomial4 :=
  ∑ n ∈ range t, monomial (n+1)
    (byteEquiv (addressByte x n) • A α (c, partner c (n+1)))

theorem offset_const (α : Color → ColorField) (c : Color) (x : AddressBits t) :
    (offset α c x).coeff 0 = 0 := by
  simp [offset,finset_sum_coeff,coeff_monomial]

theorem offset_coeff (α : Color → ColorField) (c : Color) (x : AddressBits t) (n : ℕ) :
    (offset α c x).coeff (n+1) = byteEquiv (addressByte x n) • A α (c,partner c (n+1)) := by
  unfold offset
  rw [finset_sum_coeff,Finset.sum_eq_single n]
  · simp
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hn
    rw [mem_range] at hn
    have hz : addressByte x n = 0 := by
      funext i
      exact dif_neg (by omega)
    simp [hz]

theorem offset_low (α : Color → ColorField) (c : Color) {u : ℕ} (x : AddressBits t)
    (h : ∀ i : Fin (8*t), 8*u ≤ i.val → x i = 0) : (offset α c x).natDegree ≤ u := by
  rw [natDegree_le_iff_coeff_eq_zero]
  rintro (_|n) hn
  · omega
  have hz : addressByte x n = 0 := by
    funext i
    unfold addressByte
    split
    · exact h _ (by simp; omega)
    · rfl
  rw [offset_coeff,hz,map_zero,zero_smul]

theorem offset_shape (α : Color → ColorField) (c : Color) (x : AddressBits t) :
    Address α c (partner c) t (offset α c x) := by
  refine ⟨partner_ne c,offset_const _ _ _,offset_low _ _ x (fun i hi => by omega),?_⟩
  rintro (_|n)
  · exact ⟨0,by rw [offset_const,zero_smul]⟩
  · exact ⟨_,offset_coeff _ _ _ n⟩

theorem offset_zero (α : Color → ColorField) (c : Color) :
    offset α c (0 : AddressBits t) = 0 := by
  have h (n : ℕ) : addressByte (0 : AddressBits t) n = 0 := by
    funext i
    simp [addressByte]
  simp [offset,h]

theorem offset_add (α : Color → ColorField) (c : Color) (x y : AddressBits t) :
    offset α c (x+y) = offset α c x + offset α c y := by
  ext1 n
  cases n with
  | zero => rw [coeff_add,offset_const,offset_const,offset_const,zero_add]
  | succ n =>
    have h : addressByte (x+y) n = addressByte x n + addressByte y n := by
      funext i
      simp only [addressByte,Pi.add_apply]
      split <;> simp
    rw [coeff_add,offset_coeff,offset_coeff,offset_coeff,h,map_add,add_smul]

theorem offset_injective (α : Color → ColorField) (c : Color) :
    Function.Injective (offset (t:=t) α c) := by
  intro x y he
  have hh (n : ℕ) : addressByte x n = addressByte y n := by
    apply byteEquiv.injective
    have h := congrArg (fun p : Polynomial4 => p.coeff (n+1) 0 3) he
    simpa only [offset_coeff,A,Matrix.smul_apply,smul_eq_mul,outer_entry,mul_one] using h
  funext i
  have h := congrFun (hh (i.val/8)) ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have hi : 8*(i.val/8)+i.val%8 = i.val := by omega
  simpa only [addressByte,hi,dif_pos i.isLt,Fin.eta] using h

/-- For each starting color, the first eight partners enumerate all
the other colors, without repetition. -/
theorem partner_once (i j : Color) (h : i ≠ j) :
    ∃! k : Fin 8, partner i (k.val+1) = j := by
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h.symm
  have he (r : Fin 8) : partner i (r.val+1) = i.succAbove r := by
    simp [partner,Nat.mod_eq_of_lt r.isLt]
  refine ⟨k,(he k).trans hk,fun r hr => ?_⟩
  exact Fin.succAbove_right_injective (((he r).symm.trans hr).trans hk.symm)

/-- The degree cutoff is exactly the zero-padding condition on the address. -/
theorem offset_low_iff (α : Color → ColorField) (c : Color) (x : AddressBits t) {u : ℕ} :
    (offset α c x).natDegree ≤ u ↔ ∀ i : Fin (8*t), 8*u ≤ i.val → x i = 0 := by
  refine ⟨?_,offset_low α c x⟩
  intro hd i hi
  have hz : (offset α c x).coeff (i.val/8+1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (hd.trans_lt (by omega))
  have hb : addressByte x (i.val/8) = 0 := by
    apply byteEquiv.injective
    rw [map_zero]
    simpa only [offset_coeff,A,Matrix.smul_apply,smul_eq_mul,outer_entry,mul_one,
      Matrix.zero_apply] using congrArg (fun M => M 0 3) hz
  have h := congrFun hb ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have he : 8*(i.val/8)+i.val%8 = i.val := by omega
  simpa only [addressByte,he,dif_pos i.isLt,Fin.eta,Pi.zero_apply] using h

/-- All the matrix polynomials of the indicated shape occur, uniquely. -/
theorem offset_unique (α : Color → ColorField) (c : Color) {f : Polynomial4}
    (hf : Address α c (partner c) t f) : ∃! x : AddressBits t, offset α c x = f := by
  choose b hb using hf.shape
  let x : AddressBits t := fun i =>
    (byteEquiv.symm (b (i.val/8 + 1))) ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  have he : offset α c x = f := by
    ext1 n
    cases n with
    | zero => rw [offset_const,hf.zero]
    | succ n =>
      by_cases hn : n < t
      · have hx : addressByte x n = byteEquiv.symm (b (n+1)) := by
          funext i
          have h : 8*n+i.val < 8*t := by omega
          simp only [addressByte,dif_pos h,x,show (8*n+i.val)/8 = n by omega,
            show (8*n+i.val)%8 = i.val by omega,Fin.eta]
        rw [offset_coeff,hx,LinearEquiv.apply_symm_apply,hb]
      · rw [coeff_eq_zero_of_natDegree_lt ((offset_shape α c x).degree.trans_lt (by omega)),
            coeff_eq_zero_of_natDegree_lt (hf.degree.trans_lt (by omega))]
  exact ⟨x,he,fun _ hy => offset_injective α c (hy.trans he.symm)⟩

end UnitaryQFT.Voting
