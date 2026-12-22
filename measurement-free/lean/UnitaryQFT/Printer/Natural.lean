import UnitaryQFT.Printer.Layout

/-! For a circuit template we check that relocating its gate list agrees with generating the list directly on the new wires. This justifies caching a canonical list before a recursive call. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


structure Applies {A : Type} [Reg A] {a n m : ℕ} (p : Place A n a) (q : Place A m a)
    (e : Fin n ↪ Fin m) : Prop where
  data : ∀ i, e (p.data i) = q.data i
  aux : ∀ i, e (p.aux i) = q.aux i

def Natural {A : Type} [Reg A] (c : Circuit A) : Prop :=
  ∀ {n m} {p : Place A n c.aux} {q : Place A m c.aux} {e : Fin n ↪ Fin m},
    Applies p q e → (c.emit p).map (Gate.relocate e) = c.emit q

variable {A B : Type} [Reg A] [Reg B] {a b k n m : ℕ}
  {p : Place A n a} {q : Place A m a} {e : Fin n ↪ Fin m}

theorem Applies.fst {p : Place A n (a+b)} {q : Place A m (a+b)} (h : Applies p q e) :
    Applies (Wired.fst p) (Wired.fst q) e := ⟨h.data,fun i => h.aux (i.castAdd b)⟩

theorem Applies.snd {p : Place A n (a+b)} {q : Place A m (a+b)} (h : Applies p q e) :
    Applies (Wired.snd p) (Wired.snd q) e := ⟨h.data,fun i => h.aux (Fin.natAdd a i)⟩

theorem Applies.take (h : Applies p q e) (u : b ≤ a) : Applies (p.take u) (q.take u) e :=
  ⟨h.data,fun i => h.aux (i.castLE u)⟩

theorem Applies.slice (h : Applies p q e) (u : k*b+b ≤ a) :
    Applies (Wired.slice p b k u) (Wired.slice q b k u) e :=
  ⟨h.data,fun i => h.aux ((Fin.natAdd (k*b) i).castLE u)⟩

theorem Applies.rename (h : Applies p q e) (v : Pos B ≃ Pos A) :
    Applies (p.rename v) (q.rename v) e := ⟨fun i => h.data (v i),h.aux⟩

theorem Applies.left {p : Place (A × B) n a} {q : Place (A × B) m a}
    (h : Applies p q e) : Applies p.left q.left e := ⟨fun i => h.data (.inl i),h.aux⟩

theorem Applies.extend {p : Place A n (a+b)} {q : Place A m (a+b)}
    (h : Applies p q e) (v : Pos B ≃ Fin b) :
    Applies (Wired.extend v p) (Wired.extend v q) e := by
  refine ⟨?_,h.fst.aux⟩
  rintro (i|i)
  · exact h.data i
  · exact h.snd.aux (v i)

theorem Applies.embed (h : Applies p q e) (v : Pos A ≃ Fin b) :
    (Wired.embed v p).trans e = Wired.embed v q := by
  ext i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  simp only [Wired.embed,Function.Embedding.trans_apply,Function.Embedding.coeFn_mk,
    Equiv.symm_apply_apply]
  cases j with
  | inl x => exact congrArg Fin.val (h.data (v.symm x))
  | inr x => exact congrArg Fin.val (h.aux x)

theorem applies_initial (v : Pos A ≃ Fin b) (p : Place A n a) :
    Applies (initial v a) p (Wired.embed v p) := by
  constructor
  · intro j
    simp only [initial,Wired.embed,Function.Embedding.coeFn_mk,Equiv.symm_apply_apply,Sum.elim_inl]
  · intro j
    simp only [initial,Wired.embed,Function.Embedding.coeFn_mk,Function.Embedding.trans_apply,
      Function.Embedding.inr_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,Sum.elim_inr]

theorem Natural.place {c : Circuit A} (h : Natural c)
    (v : Pos A ≃ Fin b) (p : Place A n c.aux) :
    (Wired.compile c v).map (Gate.relocate (Wired.embed v p)) = c.emit p :=
  h (applies_initial v p)

theorem natural_literal (v : Pos A ≃ Fin b) (l : List (Gate (b+a))) :
    Natural (literal v l) := by
  intro n m p q e he
  change ((l.map (Gate.relocate (embed v p))).map _) = _
  rw [move_twice,he.embed v]
  rfl

end UnitaryQFT.Preprocessing.Wired.Printer
