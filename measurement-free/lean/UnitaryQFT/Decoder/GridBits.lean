import UnitaryQFT.Decoder.Action

/-! At level u, each complete cycle contributes one byte to the row
or column address. We use exactly these bits, in their original order. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open Decoder Polynomial
variable {u t : ℕ} {c d : Color} {α : Color → ColorField}

abbrev Lane (u : ℕ) := AddressBits (u/8)

theorem side (u : ℕ) : Fintype.card (Lane u) = 2^(8*(u/8)) := by
  simp [Lane,AddressBits,ZMod.card]

theorem side_lower (u : ℕ) : 2^(u-7) ≤ Fintype.card (Lane u) := by
  rw [side]
  exact Nat.pow_le_pow_right (by decide) (by omega)

def slot (h : c ≠ d) := (partner_once c d h).exists.choose

theorem slot_partner (h : c ≠ d) {n : ℕ} (hn : n%8 = (slot h).val) :
    partner c (n+1) = d := by
  have he : partner c ((slot h).val+1) = d := (partner_once c d h).exists.choose_spec
  simpa only [partner,Nat.add_sub_cancel,hn,Nat.mod_eq_of_lt (slot h).isLt] using he

def index (r : Fin 8) (l : Fin (8*(u/8))) : Fin (8*u) :=
  ⟨64*(l.val/8)+8*r.val+l.val%8, by omega⟩

def takeBits (r : Fin 8) : AddressBits u →+ Lane u where
  toFun x l := x (index r l)
  map_zero' := rfl
  map_add' _ _ := rfl

def putBits (r : Fin 8) : Lane u →+ AddressBits u where
  toFun x i := if h : (i.val/8)%8 = r.val ∧ i.val/64 < u/8 then
    x ⟨8*(i.val/64)+i.val%8, by omega⟩ else 0
  map_zero' := by funext i; simp
  map_add' _ _ := by funext i; simp; split <;> simp

theorem take_put (r : Fin 8) (x : Lane u) : takeBits r (putBits r x) = x := by
  funext i
  have hi : ((index r i).val/8)%8 = r.val ∧ (index r i).val/64 < u/8 := by
    unfold index; simp only; omega
  simp only [takeBits,putBits,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dif_pos hi]
  congr 1
  apply Fin.ext
  unfold index; simp only; omega

def extend (_hu : u ≤ t) (h : c ≠ d) : Lane u →+ AddressBits t :=
  (Orbit.low u t).comp (putBits (slot h))

theorem shrink_extend (hu : u ≤ t) (h : c ≠ d) (x : Lane u) :
    Orbit.low t u (extend hu h x) = putBits (slot h) x :=
  Orbit.low_back hu _

theorem injective (hu : u ≤ t) (h : c ≠ d) : Function.Injective (extend hu h) := by
  intro x y he
  simpa only [shrink_extend,take_put] using congrArg (fun z =>
    takeBits (slot h) (Orbit.low t u z)) he

/-- Only the coefficients with the chosen partner can be nonzero. -/
theorem shape (α : Color → ColorField) (hu : u ≤ t) (h : c ≠ d)
    (x : Lane u) (n : ℕ) :
    ∃ b : ColorField, (offset α c (extend hu h x)).coeff n = b • A α (c,d) := by
  cases n with
  | zero => exact ⟨0,by rw [offset_const,zero_smul]⟩
  | succ n =>
    rw [offset_coeff]
    by_cases hn : n%8 = (slot h).val
    · rw [slot_partner h hn]
      exact ⟨_,rfl⟩
    have hz : addressByte (extend hu h x) n = 0 := by
      funext i
      unfold addressByte
      split
      · simp only [extend,AddMonoidHom.comp_apply,Orbit.low_bit]
        split
        · simp only [putBits,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
          rw [dif_neg (by omega)]
          rfl
        · rfl
      · rfl
    exact ⟨0,by rw [hz,map_zero,zero_smul,zero_smul]⟩

theorem product (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (x y : Lane u) :
    (1+offset α c (extend hu h x)) * (1+offset α d (extend hu h.symm y)) =
      1+(offset α c (extend hu h x)+offset α d (extend hu h.symm y)) := by
  have hz : offset α c (extend hu h x) * offset α d (extend hu h.symm y) = 0 := by
    ext1 n
    rw [coeff_mul,coeff_zero]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ _
    obtain ⟨a,he⟩ := shape α hu h x i
    obtain ⟨b,hf⟩ := shape α hu h.symm y j
    simp only [he,hf,Matrix.smul_mul,Matrix.mul_smul,
      (matrix_zero ha (p:=(c,d)) (q:=(d,c)) h h.symm).mpr (.inr rfl),smul_zero]
  rw [add_mul,one_mul,mul_add,mul_one,hz]
  abel

theorem commute (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (x y : Lane u) :
    moveBy α d (moveBy α c i (extend hu h x)) (extend hu h.symm y) =
    moveBy α c (moveBy α d i (extend hu h.symm y)) (extend hu h x) := by
  unfold moveBy
  rw [act_mul i (offset_const _ _ _) (offset_const _ _ _) (by
        rw [coeff_add,offset_const,offset_const,zero_add]) (product ha hu h x y),
      act_mul i (offset_const _ _ _) (offset_const _ _ _) (by
        rw [coeff_add,offset_const,offset_const,zero_add]) (product ha hu h.symm y x),
      add_comm (offset α c _)]

theorem transverse (ha : Colors α) (h : c ≠ d) (i : Position t) {x y : AddressBits t}
    (he : moveBy α c i x = moveBy α d i y) : x = 0 ∧ y = 0 := by
  have h₁ := offset_shape α c x
  have h₂ := offset_shape α d y
  have hh := act_inj i h₁.zero h₂.zero h₁.degree h₂.degree he
  rw [← hh] at h₂
  have hz := address_intersection ha h h₁ h₂
  exact ⟨offset_injective α c (hz.trans (offset_zero α c).symm),
    offset_injective α d (hh.symm.trans (hz.trans (offset_zero α d).symm))⟩

end UnitaryQFT.Voting.Grid
