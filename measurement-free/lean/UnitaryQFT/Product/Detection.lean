import UnitaryQFT.Product.Network

/-! Local detection at a receiver. It is enough to count overloaded
positions by incoming active edges, without testing their magnitudes. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix
open scoped Classical
variable {M p b D R T g : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]
  (G : Net p b I C)

def Sends (M : ℕ) : Prop :=
  ∀ (i : Fin 5) (u : I × ZMod p) (t : C → ZMod M), (∃ c, M ≤ 32*mag (t c)) →
    degree b i ≤ 4 * (univ.filter fun k : Fin (degree b i) =>
      M < 128*mag (G.scalar ⟨i,k⟩ ((G.lift ⟨i,k⟩).symm u) t)).card

def Detects (M T : ℕ) : Prop :=
  ∀ (v : I × ZMod p) (a : Ports b → ZMod M),
    (univ.filter fun e => a e ≠ 0).card ≤ T →
    (∃ e, M < 128*mag (a e)) → ∃ c, M < 8192*mag (G.collect v a c)

def hot (D : ℕ) (X : Fin 5 → Grid M (I × C)) (v : I × ZMod p) :=
  univ.filter fun e : Ports b => G.lift e v ∈ active p D (X e.1)

def overload (D T : ℕ) (X : Fin 5 → Grid M (I × C)) :=
  univ.filter fun v => T < (G.hot D X v).card

theorem weak {X : Fin 5 → Grid M (I × C)} {v : I × ZMod p} {e : Ports b}
    (h : e ∉ G.hot D X v) :
    D*mag (G.arrival X v e) ≤ Fintype.card C*M := by
  have hn : ∀ c, D*mag (block (X e.1) (G.lift e v) c) < M := by
    simpa [hot,block] using h
  unfold arrival scalar
  apply (Nat.mul_le_mul_left D (mag_sum _ _)).trans
  rw [Finset.mul_sum]
  exact (Finset.sum_le_card_nsmul _ _ _ (fun c _ => (hn c).le)).trans
    (Nat.mul_le_mul_right M (card_le_univ _))

theorem arrives (recv : G.Detects M T)
    (margin : 8192*(Fintype.card (Ports b)*Fintype.card C+1) ≤ D)
    {X : Fin 5 → Grid M (I × C)} {z : Grid M (I × C)}
    (zero : ∀ v c, G.collect v (G.arrival X v) c + block z v c = 0)
    {v : I × ZMod p} {e : Ports b} (he : M < 128*mag (G.arrival X v e)) :
    v ∈ G.overload D T X ∪ active p D z := by
  by_contra hv
  rw [mem_union,not_or] at hv
  have hn : (G.hot D X v).card ≤ T := by simpa [overload] using hv.1
  have hz : ∀ c, D*mag (block z v c) < M := by simpa [block] using hv.2
  have hs : e ∈ G.hot D X v := by
    by_contra hn'
    have h := G.weak hn'
    have hi : e ∈ (univ : Finset (Ports b)) := mem_univ _
    have hc : 0 < Fintype.card (Ports b) := by rw [← card_univ]; exact card_pos.mpr ⟨_,hi⟩
    have hd : 128*Fintype.card C ≤ D := by nlinarith
    nlinarith [Nat.mul_le_mul_right (mag (G.arrival X v e)) hd,
      Nat.mul_le_mul_left (Fintype.card C) he.le,
      Nat.mul_le_mul_right (mag (G.arrival X v e)) (show 128*(Fintype.card C+1) ≤ D by nlinarith)]
  let a := fun e => if e ∈ G.hot D X v then G.arrival X v e else 0
  have ha : (univ.filter fun e => a e ≠ 0).card ≤ T := by
    refine le_trans (card_le_card ?_) hn
    intro e he'
    by_contra h
    simp [a,h] at he'
  obtain ⟨c,hc⟩ := recv v a ha ⟨e,by simpa [a,hs]⟩
  let f := fun e => (if c ∈ G.beta e v.1 then a e else 0) -
    (if c ∈ G.beta e v.1 then G.arrival X v e else 0)
  have heq : G.collect v a c = (∑ e, f e) + -block z v c := by
    rw [← eq_neg_of_add_eq_zero_left (zero v c)]
    unfold f
    rw [sum_sub_distrib]
    exact (sub_add_cancel _ _).symm
  have hf (e : Ports b) : D*mag (f e) ≤ Fintype.card C*M := by
    by_cases h : c ∈ G.beta e v.1
    · by_cases h' : e ∈ G.hot D X v
      · simp [f,h,h',a]
      · simpa [f,h,h',a] using G.weak h'
    · simp [f,h]
  have hb : D*mag (G.collect v a c) ≤ (Fintype.card (Ports b)*Fintype.card C+1)*M := by
    rw [heq]
    apply (Nat.mul_le_mul_left D (mag_add _ _)).trans
    rw [mag_neg,mul_add,add_mul,one_mul,mul_assoc]
    refine Nat.add_le_add ?_ (hz c).le
    apply (Nat.mul_le_mul_left D (mag_sum _ _)).trans
    rw [Finset.mul_sum]
    simpa using sum_le_card_nsmul univ _ _ (fun e _ => hf e)
  have hm := Nat.mul_le_mul_right (mag (G.collect v a c)) margin
  have hh : 0 < Fintype.card (Ports b)*Fintype.card C+1 := by omega
  nlinarith [Nat.mul_lt_mul_of_pos_left hc hh]

end UnitaryQFT.Product.Cyclic.Net
