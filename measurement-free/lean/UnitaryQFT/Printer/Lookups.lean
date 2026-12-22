import UnitaryQFT.Printer.AnswerRows
import UnitaryQFT.Order.Hits

/-! The array addresses for a table request and the marks for repeated queries are computed bit by bit. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ} {p : ∀ i, Place (A i) (n i) (a i)}
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
open BitPlans Wired.Order
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {u v w q t : S → ℕ} {o : ∀ i, Pos (A i) ≃ Fin (a i)} {z : ∀ i, Pos (B i) ≃ Fin (b i)}

theorem Map.rowRead (fm : FastNat S m) (fn : FastNat S n) (q u : S → ℕ)
    (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))] :
    Map S (fun i => Wired.Order.rowRead (n i) (m i) (q i) (u i) (A i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).1.val < n (r i)) (hj.fst.val.lt (fn.pull l))
  · intro U x s h
    simp only [Wired.Order.rowRead,h,↓reduceDIte]
    exact ((((hj.fst.val.pull s).fin h).pair (hj.snd.pull s)).inl _).inr _
  · intro U x s h
    simp only [Wired.Order.rowRead,h,↓reduceDIte]
    apply Fast.either (hj.snd.pull s)
    · intro V y z v t he
      simp only [he,Sum.elim_inl]
      have C := (hj.fst.val.sub (fn.pull l)).pull (s.comp z)
      apply Fast.branch (P:=fun i => (j (x (y i))).1.val-n (r (x (y i))) < m (r (x (y i))))
        (C.lt (fm.pull (l.comp (s.comp z))))
      · intro W g a ha
        simp only [ha,↓reduceDIte]
        exact ((((C.pull a).fin ha).pair (t.pull a)).inr _).inr _
      · intro W g a ha
        simp only [ha,↓reduceDIte]
        exact (Fast.fixed _ false).inl _
    · intro V y z v t he
      simp only [he,Sum.elim_inr]
      apply Fast.either t
      · intro W g a u t hu
        simp only [hu,Sum.elim_inl]
        exact (Fast.fixed _ true).inl _
      · intro W g a u t hu
        simp only [hu,Sum.elim_inr]
        exact (Fast.fixed _ false).inl _

theorem Codes.query (p : Order S o) (fa : FastNat S a)
    (fm : FastNat S m) (fn : FastNat S n) (fq : FastNat S q)
    (fu : FastNat S u) (su : Tiny S u) (h : ∀ i, n i+m i ≤ 2^u i) :
    Codes S (fun i => queryCode (o i) (q i) (h i)) := by
  have P := (FastNat.const S 2).power fu su
  unfold queryCode
  apply Codes.weaken
  apply Codes.thenDo _ _ (p.array fa _) (P.mul fa)
  · apply Codes.pre (Codes.lookup p fa fu su fq (fun _ => rfl)) (Map.rowRead fm fn q u A)
      ((p.row fq).array (A:=fun i => Row (q i) (A i)) (fa.row fq) _) (P.mul (fa.row fq))
  · apply Codes.shuffle p fa fm
    exact ⟨fun s _ x => Fast.byValue ((fn.pull s).add x.val)⟩

theorem Codes.markInput (fm : FastNat S m) (fq : FastNat S q) (sq : Tiny S q) :
    Codes S (fun i => Wired.Order.markInput (m i) (q i)) := by
  have P := (FastNat.const S 2).power fq sq
  have H := (FastNat.const S 1).row fq
  have E := ((orderBool S).row (A:=fun _ => Bool) fq).array (A:=fun i => Row (q i) Bool) H m
  unfold Codes Wired.Order.markInput Code.read
  apply Plans.fromRead (E.join ((orderWord q).array (A:=fun i => Word (q i)) fq _) (fm.mul H))
    ((fm.mul H).add (P.mul fq))
  apply Map.elim
  · constructor
    intro T r l j hj
    apply Fast.either hj.snd
    · intro U x s v t he
      simp only [he,Sum.elim_inl]
      exact ((hj.fst.pull s).pair t).inr _
    · intro U x s v t he
      simp only [he,Sum.elim_inr]
      apply Fast.either t
      · intro W g a u t hu
        simp only [hu,Sum.elim_inl]
        exact (Fast.fixed _ false).inl _
      · intro W g a u t hu
        simp only [hu,Sum.elim_inr]
        exact (Fast.fixed _ true).inl _
  · exact ⟨fun _ _ x => (x.fst.val.digit x.snd.val).bool.inl _⟩

theorem Codes.markAll (fm : FastNat S m) (fq : FastNat S q) (sq : Tiny S q)
    (fu : FastNat S u) (su : Tiny S u) (h : ∀ i, m i+2^q i ≤ 2^u i) :
    Codes S (fun i => Wired.Order.markAll (q i) (u i) (h i)) := by
  have P := (FastNat.const S 2).power fq sq
  have H := (FastNat.const S 1).row fq
  have E := ((orderBool S).row (A:=fun _ => Bool) fq).array (A:=fun i => Row (q i) Bool) H m
  unfold Wired.Order.markAll
  apply Codes.weaken
  apply Codes.same
  exact (Codes.markInput fm fq sq).thenDo
    (Codes.query (A:=fun _ => Bool) (orderBool S) (.const S 1) P fm fq fu su h)
    (E.join ((orderWord q).array (A:=fun i => Word (q i)) fq _) (fm.mul H))
    ((fm.mul H).add (P.mul fq))

end UnitaryQFT.Preprocessing.Wired.Printer
