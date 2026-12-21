import UnitaryQFT.Product.TicketWeight
import UnitaryQFT.Product.LabelQuery

/-! For a fixed degree k the first k slots specify the ordered tuple.
The other slots can take arbitrary values. We count the addresses of
each monomial before rounding its acceptance probability. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Finset
open scoped Classical
variable {s p q : ℕ}

def allocated (j : Terms s p q) (z : Packed s q) : Prop :=
  if j.1.val = 0 then z.1 = false else Encodes (some j) z

theorem allocation_unique (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s)
    {i j : Terms s p q} {z : Packed s q}
    (hi : allocated i z) (hj : allocated j z) : i = j := by
  obtain ⟨k,u⟩ := i
  obtain ⟨l,v⟩ := j
  simp only [allocated,Encodes] at hi hj
  split at hi <;> split at hj
  · have hk : k = l := Fin.ext (by omega)
    subst l
    have hu : u = v := funext fun a => False.elim (by have := a.isLt; omega)
    rw [hu]
  · simp_all
  · simp_all
  · have hk : k = l := Fin.ext (by omega)
    subst l
    have hu : u = v := by
      funext a
      have he := (hi.2.2 a).symm.trans (hj.2.2 a)
      have := congrArg (unpack p q) he
      simpa only [unpack_pack hp hq hs,Option.some.injEq] using this
    rw [hu]

private theorem slots {D : Type} [Fintype D] {k b : ℕ} (h : k ≤ b) (v : Fin k → D) :
    (∑ z : Fin b → D, if ∀ i, z (Fin.castLE h i) = v i then (1:ℝ) else 0) =
      (Fintype.card D:ℝ)^(b-k) := by
  classical
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [← Equiv.sum_comp (Fin.appendEquiv k a),Fintype.sum_prod_type]
  have he (x : Fin k → D) (y : Fin a → D) :
      (∀ i, Fin.appendEquiv k a (x,y) (Fin.castLE h i) = v i) ↔ x = v := by
    change (∀ i, Fin.append x y (Fin.castAdd a i) = v i) ↔ _
    simp only [Fin.append_left,funext_iff]
  simp_rw [he]
  simp [sum_ite_irrel]

theorem allocation_count (hq : 4 ≤ q) (hs : 1 ≤ s) (j : Terms s p q) :
    (∑ z : Packed s q, if allocated j z then (1:ℝ) else 0) *
      (2 * (factor s j.1.val:ℝ)) = Fintype.card (Packed s q) := by
  have hd : j.1.val ≤ degree s q := Nat.le_of_lt_succ j.1.isLt
  have hq' : degree s q ≤ s :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le (4*s) q).trans
      (by rw [mul_comm q s]; nlinarith : 4*s ≤ q*s)) (by omega)
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hx : j.1.val < 2^logSize s := by omega
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases hk : j.1.val = 0
  · simp [allocated,hk,factor,Packed,Fintype.card_prod]
    ring
  let d : Word (logSize s) := j.1.val
  have hval : d.val = j.1.val := by rw [show d = _ from rfl,ZMod.val_natCast,Nat.mod_eq_of_lt hx]
  have hd' (a : Word (logSize s)) : a.val = j.1.val ↔ a = d :=
    ⟨fun h => by rw [← ZMod.natCast_zmod_val a,h],fun h => h ▸ hval⟩
  simp only [allocated,if_neg hk,Encodes,Bool.false_eq_true,false_and,↓reduceIte,
    true_and,sum_const_zero,add_zero,Fintype.sum_prod_type,hd']
  rw [sum_eq_single d]
  · simp only [true_and]
    have he : (∑ x : Positions s q → Padded s,
        if ∀ i, x (Fin.castLE hd i) = pack (j.2 i) then (1:ℝ) else 0) =
        (Fintype.card (Padded s):ℝ)^(degree s q-j.1.val) := by
      refine Eq.trans ?_ (slots hd (fun i => pack (j.2 i)))
      refine sum_congr rfl fun x _ => ?_
      split <;> simp_all only
    rw [he]
    simp only [factor,if_neg hk,Packed,Fintype.card_prod,Fintype.card_bool,
      Positions,Fintype.card_fun,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hw : Fintype.card (Word (logSize s)) = 2^logSize s := ZMod.card _
    rw [hw,Nat.cast_pow,Nat.cast_ofNat]
    conv_rhs => rw [← Nat.sub_add_cancel hd,pow_add]
    ring
  · intro a _ ha; simp [ha]
  · simp

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
