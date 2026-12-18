import LinearQFT.Assembly.Controlled
import LinearQFT.Circuit.Adder

/-! Address arithmetic for the word operations. The low bit comes first. -/

namespace LinearQFT.Assembly
open Circuit Resource

def words (x y : Span) (p : ℕ) : Frame (Pair p) := pair (word x p) (word y p)

theorem View.cast {a b : ℕ} (e : a = b) (x : Span) :
    View (castWord e) (word x a) (word x b) := by
  subst b
  exact refl _

theorem View.join (x : Span) (a b : ℕ) :
    View (joinEquiv a b) (pair (word (x.drop b) a) (word x b)) (word x (a+b)) := by
  intro i
  change Fin (a+b) at i
  by_cases hi : i.val < b
  · refine ⟨Sum.inr (⟨i.val,hi⟩ : Fin b),rfl,?_⟩
    rintro ⟨u,v⟩
    change (joinWord u v).val.testBit i.val = v.val.testBit i.val
    rw [← join_low u v, Nat.testBit_mod_two_pow]
    simp [hi]
  · refine ⟨Sum.inl (⟨i.val-b,by omega⟩ : Fin a),?_,?_⟩
    · simp [Nat.add_sub_of_le (le_of_not_gt hi)]
    · rintro ⟨u,v⟩
      change (joinWord u v).val.testBit i.val = u.val.testBit (i.val-b)
      rw [← join_high u v, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]

theorem View.bit (x : Span) : View oneBit (word x 1) (one (x.get 0)) :=
  fun _ => ⟨(0 : Fin 1),rfl,fun _ => rfl⟩

theorem View.packBits (x : Span) (p : ℕ) :
    View (pack p) (pair (word (x.drop 1) p) (one (x.get 0))) (word x (p+1)) :=
  ((refl _).prod (bit x).symm).trans (join x p 1)

theorem View.interleave {A B C D : Type} [Reg A] [Reg B] [Reg C] [Reg D]
    (x : Frame A) (y : Frame B) (z : Frame C) (w : Frame D) :
    View (Equiv.prodProdProdComm _ _ _ _) (pair (pair x y) (pair z w))
      (pair (pair x z) (pair y w)) := by
  rintro ((i|i)|(i|i))
  · exact ⟨Sum.inl (Sum.inl i),rfl,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i),rfl,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i),rfl,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i),rfl,fun _ => rfl⟩

theorem View.gatherBits (x y : Span) (k : Wire) (p : ℕ) :
    View (Adder.gather p)
      (pair (words (x.drop 1) (y.drop 1) p) (three (x.get 0) (y.get 0) k))
      (pair (words x y (p+1)) (one k)) :=
  (assoc _ _ _).symm.trans
    (((interleave _ _ _ _).trans ((packBits x p).prod (packBits y p))).prod (refl _))

theorem View.zoomBits (x y : Span) (i j k : Wire) (p : ℕ) :
    View (Adder.zoom p) (pair (words x y p) (three i j k))
      (pair (pair (words x y p) (one i)) (pair (one j) (one k))) :=
  ((refl _).prod (assoc _ _ _)).trans (assoc _ _ _).symm

end LinearQFT.Assembly
