import UnitaryQFT.Product.ModularShear

/-! Gate cost of the full recursive substitution. Only one child is
recursive and it has half the width. The constants depend on the fixed
port tables and block sizes, independently of the depth and word width. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Modular
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding
open scoped Classical
variable {M p s r g h b n m l a j k : ℕ} [NeZero M] {C : Type} [Fintype C] [DecidableEq C]

omit [NeZero M] in
theorem bottom_fast (hp : M+1 = 2^p) (n : ℕ) (C : Type) [Fintype C] [DecidableEq C] :
    Fast p (bottom M n C) (n*Fintype.card C*N p) := by
  let f (z : W p (Fin n × C)) (i : Slice n C) :=
    if i.1 = 0 then z i.2 else 0
  have hf : Projection f := by
    rintro ⟨i,u⟩
    by_cases h : i.1 = 0
    · exact .inr ⟨(i.2,u),fun _ => by simp [f,h]⟩
    · exact .inl ⟨false,fun _ => by simp [f,h]⟩
  have hc := ((normalize hp (Fin n × C)).pre
    (Projection.fst (B:=W p (Seed n C)))).map hf
  rw [Fintype.card_prod,Fintype.card_fin] at hc
  suffices hh : use p (firstRow M n C)
      (0 : Matrix (Seed n C) (Slice n C) (ZMod M)) (n*Fintype.card C*N p) from ⟨hh,hh⟩
  unfold use
  convert hc using 1
  funext z i
  obtain ⟨i,u⟩ := i
  by_cases hi : i = 0 <;> simp [enc,firstRow,mulVec,dotProduct,f,hi,Ne.symm,encode]

def level (p b c : ℕ) := 2*price p b c + 2*N p

set_option maxHeartbeats 600000 in
theorem fork_fast [NeZero p] (hp : M+1 = 2^p) (e : n = 2*m) (d : l = 2*n)
    (G : Net p b (Fin n) C) (H : Net p b (Fin m) C) {f : Node M n C}
    (ih : Fast p f (n*Fintype.card C * level p b (Fintype.card C))) :
    Fast p (fork e d G H f) (l*Fintype.card C * level p b (Fintype.card C)) := by
  have sub := ih.relabel (Equiv.refl _) (side e C) (Equiv.refl _)
  have hc := (((one hp G).thenCheck hp sub).reserve hp (Slice m C)).thenCheck hp (one hp H)
  unfold fork
  refine Fast.relabel _ _ _ (hc.mono ?_)
  simp only [Slice,Fintype.card_prod,Fintype.card_fin,d,e,level]
  ring_nf
  omega

theorem tree_fast [NeZero p] (hp : M+1 = 2^p) (a : ℕ)
    (G : ∀ i : ℕ, Net p b (Fin i) C) (j : ℕ) :
    Fast p (tree M a G j) (span a j*Fintype.card C*level p b (Fintype.card C)) := by
  induction j with
  | zero =>
    rw [tree]
    exact (bottom_fast hp _ _).mono (Nat.mul_le_mul_left _ (by unfold level;omega))
  | succ j ih =>
    rw [tree]
    exact fork_fast hp rfl _ _ _ ih

theorem level_linear (hp : 1 ≤ p) (b c : ℕ) : level p b c ≤ level 1 b c * p := by
  have hm (x : ℕ) : x ≤ x*p := Nat.le_mul_of_pos_right _ hp
  unfold level price costPerBlock term N A S
  ring_nf
  nlinarith only [hm (b^2*c),hm (b*c),hm (b^2),hm b,hp]

theorem flat_fast [NeZero p] (hp : M+1 = 2^p) (a j : ℕ)
    (G : ∀ i : ℕ, Net p b (Fin i) C) :
    Fast p ((tree M a G j).renumber (enumeration _ _) (numbering _ _)) (level 1 b (Fintype.card C)*(p*span a j*Fintype.card C)) := by
  have he := (tree_fast hp a G j).relabel (enumeration _ _) (Equiv.refl _) (numbering _ _)
  apply he.mono
  apply (Nat.mul_le_mul_left _ (level_linear (NeZero.pos p) _ _)).trans
  exact le_of_eq (by ring)

end UnitaryQFT.Product.Cyclic.Modular
