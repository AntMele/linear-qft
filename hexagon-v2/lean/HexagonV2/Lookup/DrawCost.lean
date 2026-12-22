import HexagonV2.Lookup.Draw

/-!
# Gate and depth bounds for sparse table guesses

One instance of the tree and one parallel array of independent
selectors suffice to produce the payloads and their description mask.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

private def toCells (A B C D : Type) : ((A × B × C) × D) ≃ ((A × D) × C × B) where
  toFun z := ((z.1.1,z.2),(z.1.2.2,z.1.2.1))
  invFun z := ((z.1.1,(z.2.2,z.2.1)),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toCells_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (toCells A B C D) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩

private def fromCells (A B C D : Type) : ((A × B) × C × D) ≃ (A × C × D × B) where
  toFun z := (z.1.1,(z.2.1,(z.2.2,z.1.2)))
  invFun z := ((z.1,z.2.2.2),(z.2.1,z.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem fromCells_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (fromCells A B C D) := by
  rintro (k|(k|(k|k)))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩

def packCell (z : Cell A) : Cell A × A := ((z.1,keep z),pin z.1 A)

theorem pack_cost (hc : Mux c) (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (packCell (A:=A)) ((c+80)*(width A+1)) ((c+80)*(width A+1)) := by
  have hh := ((Pick.fst Bool A).compute.fork (keep_cost hc A)).fork
    ((pin_cost A).onFirst A)
  refine hh.mono (by rw [width_bool]; ring_nf; omega) ?_
  have h := (round_length (width A)).2
  have hb := Nat.mul_le_mul_left c h
  ring_nf
  omega

theorem draw_cost (hc : Mux t) (T : Tree k c) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (ha : width A ≤ u) (hk : k ≤ u) :
    Computes (draw (A:=A) T) ((t+c+130)*2^k*(u+1)) ((t+c+130)*(u+1)) := by
  have hi := (T.computes.tensor (Computes.copy (Fin (2^k) → A))).input
    (Wiring.assoc _ _ _).symm
  have he := ((pack_cost hc A).rows (Fin (2^k))).input (split_layout _ Bool A).symm
  have hh := ((he.output (split_layout _ _ _)).tensor (Computes.copy (Bool × T.Coins))).input
    (toCells_layout _ _ _ _)
  have ho := hi.seq (hh.output (fromCells_layout _ _ _ _))
  apply ho.mono
  · have hw := T.width_le
    have hu := Nat.mul_le_mul_left (2^k) ha
    have hv := Nat.mul_le_mul_left t hu
    simp only [width_prod,width_bool,width_array,Fintype.card_fin]
    ring_nf at hu hv ⊢
    omega
  · have hb := Nat.mul_le_mul_left t ha
    have hd := Nat.mul_le_mul_left c hk
    ring_nf
    omega

theorem guesses :
    ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {k u : ℕ},
      k ≤ u → width A ≤ u → Nonempty (Guess A (2^k) u c) := by
  obtain ⟨t,ht⟩ := mux_cost
  obtain ⟨c,hc⟩ := Marks.tree
  refine ⟨t+c+130,fun A _ _ _ k u hk ha => ?_⟩
  obtain ⟨T⟩ := hc k
  refine ⟨⟨Rolls T A,drawMask T,drawExpected T,draw T,?_,?_,draw_fixed T,
    draw_cost ht T A ha hk,draw_clean T,fun x z _ => draw_valid T x z,draw_complete T⟩⟩
  · have hw := T.width_le
    have hu := Nat.mul_le_mul_left (2^k) ha
    simp only [Rolls,width_prod,width_array,Fintype.card_fin]
    ring_nf at hu ⊢
    omega
  · intro x
    apply (draw_price T x).trans
    rw [mul_right_comm _ (population x)]
    exact Nat.mul_le_mul_right _ (by ring_nf; omega)

end HexagonV2.Lookup
