import HexagonV2.Atoms.Budget

/-!
# Encoding the four test families

Each label records one word and two bit positions. The sign branch
uses the window width itself as its right position. This choice makes
the encoding injective, including at the boundary.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

/-- The range checks, independent of the group carrying the item. -/
def admitted (q t g : ℕ) (d : Item p) : Prop :=
  word d < g ∧ left d < (if shift d then t else q*word d) ∧
  (if hi d then (if neg d then right d = t else right d < t) else right d < q)

theorem legal_iff (d : Item p) (q t g D i : ℕ) :
    legal q t g D i d ↔ admitted q t g d ∧ q*word d / 2^D = i := by
  unfold legal admitted
  tauto

theorem word_bound (hq : q*(g+1) = 2^p) : g < 2^p := by
  have hp : 0 < q := Nat.pos_of_mul_pos_right (hq.symm ▸ (by positivity : 0 < 2^p))
  exact (Nat.le_mul_of_pos_left (g+1) hp).trans_eq hq

theorem width_bound (hq : q*(g+1) = 2^p) : q ≤ 2^p :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos g)).trans_eq hq

theorem index_bound (hq : q*(g+1) = 2^p) (i : Fin g) : q*i.val < 2^p := by
  have hp : 0 < q := Nat.pos_of_mul_pos_right (hq.symm ▸ (by positivity : 0 < 2^p))
  exact (Nat.mul_lt_mul_of_pos_left (i.isLt.trans (Nat.lt_succ_self _)) hp).trans_eq hq

def encode (p : ℕ) (d : Index q t g) : Item p :=
  match d with
  | ⟨i,.inl (a,b)⟩ => ((false,false),i.val,a.val,b.val)
  | ⟨i,.inr (.inl (a,b))⟩ => ((false,true),i.val,a.val,b.val)
  | ⟨i,.inr (.inr (.inl (a,b)))⟩ => ((true,false),i.val,a.val,b.val)
  | ⟨i,.inr (.inr (.inr a))⟩ => ((true,true),i.val,a.val,t)

private theorem enc_val (hq : q*(g+1) = 2^p) (i : Fin g) : (i.val:Word p).val = i.val :=
  ZMod.val_natCast_of_lt (i.isLt.trans (word_bound hq))

theorem encode_word (hq : q*(g+1) = 2^p) (d : Index q t g) :
    word (encode p d) = d.1.val := by
  rcases d with ⟨i,(⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a)⟩ <;> exact enc_val hq i

theorem valF {a : ℕ} (h : a ≤ 2^p) (i : Fin a) : (i.val:Word p).val = i.val :=
  ZMod.val_natCast_of_lt (i.isLt.trans_le h)

theorem encoded (ht : t < q) (hq : q*(g+1) = 2^p) (d : Index q t g) :
    admitted q t g (encode p d) := by
  have hw := width_bound hq
  have hb := ht.trans_le hw
  obtain ⟨i,X⟩ := d
  have hl := (index_bound hq i).le
  rcases X with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a) <;>
    simp [admitted, encode, hi, neg, left, right, word, shift, enc_val hq,
      valF hl, valF hw, valF hb.le, ZMod.val_natCast_of_lt hb, i.isLt, a.isLt]

theorem encode_surj {d : Item p} (h : admitted q t g d) : ∃ v : Index q t g, encode p v = d := by
  rcases d with ⟨⟨u,v⟩,i,a,b⟩
  cases u <;> cases v <;> simp only [admitted, shift, hi, neg, word, left, right,
    Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and, Bool.false_eq_true,
    if_true, if_false] at h
  · exact ⟨⟨⟨_,h.1⟩,.inl (⟨_,h.2.1⟩,⟨_,h.2.2⟩)⟩, by simp [encode]⟩
  · exact ⟨⟨⟨_,h.1⟩,.inr (.inl (⟨_,h.2.1⟩,⟨_,h.2.2⟩))⟩, by simp [encode]⟩
  · exact ⟨⟨⟨_,h.1⟩,.inr (.inr (.inl (⟨_,h.2.1⟩,⟨_,h.2.2⟩)))⟩, by simp [encode]⟩
  · exact ⟨⟨⟨_,h.1⟩,.inr (.inr (.inr ⟨_,h.2.1⟩))⟩, by simp [encode, ← h.2.2]⟩

theorem encode_injective (ht : t < q) (hq : q*(g+1) = 2^p) :
    Function.Injective (encode (q:=q) (t:=t) (g:=g) p) := by
  rintro ⟨i,X⟩ ⟨l,Y⟩ he
  have hw := congrArg word he
  rw [encode_word hq, encode_word hq] at hw
  obtain rfl := Fin.ext (show i.val = l.val from hw)
  have hl := (index_bound hq i).le
  have hq' := width_bound hq
  have ht' := ht.le.trans hq'
  have hv := congrArg (fun d => (d.1,left d,right d)) he
  rcases X with (⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|a) <;>
    rcases Y with (⟨r,s⟩|⟨r,s⟩|⟨r,s⟩|r) <;>
    simp [encode, left, right, valF hl, valF hq', valF ht'] at hv
  all_goals
    simp only [Sigma.mk.injEq, heq_eq_eq, Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq,
      Fin.ext_iff, true_and]
    exact hv

end HexagonV2.Atoms
