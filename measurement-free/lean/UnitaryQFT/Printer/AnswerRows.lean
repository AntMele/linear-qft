import UnitaryQFT.Printer.RouteRows
import UnitaryQFT.Printer.PassRows
import UnitaryQFT.Order.Lookup

/-! Producing the address comparison, the prefix scan and the final record selection. -/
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

variable {j : ∀ i, Fin (n i)}

omit [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] in
theorem Order.row (p : Order S o) (fq : FastNat S q) :
    Order S (fun i => rowOrder (o i) (q i)) :=
  (orderWord q).join ((orderBool S).join p (.const S 1)) fq

theorem FastNat.row (fa : FastNat S a) (fq : FastNat S q) :
    FastNat S (fun i => q i+(1+a i)) :=
  fq.add ((FastNat.const S 1).add fa)

theorem Map.joinLines (a : S → ℕ) (fb : FastNat S b) :
    Map S (fun i => Wired.Order.joinLines (a i) (b i)) := by
  constructor
  intro T r l j hj
  apply Fast.branch (P:=fun i => (j i).val < b (r i)) (hj.val.lt (fb.pull l))
  · intro U q s h
    simp only [Wired.Order.joinLines,h,↓reduceDIte]
    exact (((hj.val.pull s).fin h).inr _).inr _
  · intro U q s h
    simp only [Wired.Order.joinLines,h,↓reduceDIte]
    apply Fast.inr
    apply Fast.inl
    exact Fast.byValue ((hj.val.pull s).sub (fb.pull (l.comp s)))

theorem Map.tagRead (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    (q : S → ℕ) : Map S (fun i => Wired.Order.tagRead (q i) (A i)) := by
  unfold Wired.Order.tagRead
  apply Map.thenMap (Map.joinLines q (.const S 1))
  apply Map.elim
  · exact ⟨fun _ _ x => x.inl _⟩
  · apply Map.thenMap _ (Map.inr S _ _)
    apply Map.elim
    · exact ⟨fun _ _ x => x.inl _⟩
    · exact ⟨fun _ _ _ => ((Fast.trivial _).inl _).inr _⟩

theorem Codes.resolve (p : Order S o) (fa : FastNat S a) (fq : FastNat S q)
    (hj : Fast S j) : Codes S (fun i => Wired.Order.resolve (o i) (q i) (j i)) := by
  unfold Wired.Order.resolve
  apply Codes.weaken
  apply Codes.select p fa
  · apply Codes.meet
    · apply Codes.inv
      exact Codes.wire ((hj.pair (((Fast.trivial S).inl _).inr _)).inr _)
    · apply Codes.equal _ _ fq
      · unfold Codes Code.read
        exact Plans.fromRead (orderWord _) fq
          ⟨fun s _ x => (((hj.pull s).pair (x.inl _)).inr _).inr _⟩
      · unfold Codes Code.read
        exact Plans.fromRead (orderWord _) fq
          ⟨fun s _ x => (((hj.pull s).pair (x.inl _)).inl _).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead p fa
      ⟨fun s _ x => (((hj.pull s).pair ((x.inr _).inr _)).inr _).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead p fa ⟨fun _ _ _ => (Fast.fixed _ false).inl _⟩

theorem Codes.sweep (p : Order S o) (fa : FastNat S a) (fn : FastNat S n)
    (fu : FastNat S u) (su : Tiny S u) (fq : FastNat S q) :
    Codes S (fun i => sweepCode (o i) (n i) (u i) (q i)) := by
  have E := (p.row fq).array (A:=fun i => Row (q i) (A i)) (fa.row fq) n
  have W := fn.mul (fa.row fq)
  unfold sweepCode
  apply Codes.weaken
  apply Codes.thenDo _ _ (E.join E W) (W.add W)
  · apply Codes.both
    · unfold Codes Code.read
      exact Plans.fromRead E W ⟨fun _ _ x => x.inr _⟩
    · apply Codes.scan (p.row fq) (fa.row fq) _ _ fn fu su
      · exact fun _ _ _ => rfl
      · exact ⟨fun _ _ _ => (((Fast.trivial _).inl _).inr _).inr _⟩
  · apply Codes.gather (Indexing.fin fn) p fa ((FastNat.const S 70000).mul ((fq.add fa).succ))
    intro T r l j hj
    exact Codes.resolve (p.pull l) (fa.pull l) (fq.pull l) hj

theorem Codes.lookup (p : Order S o) (fa : FastNat S a)
    (fu : FastNat S u) (su : Tiny S u) (fq : FastNat S q) (hn : ∀ i, n i = 2^u i) :
    Codes S (fun i => lookupCode (o i) (u i) (q i) (hn i)) := by
  have fn : FastNat S n := by
    rw [show n = (fun i => 2^u i) from funext hn]
    exact (FastNat.const S 2).power fu su
  unfold lookupCode
  apply Codes.weaken
  exact Codes.route (p.row fq) (fa.row fq) p fa (fun i => read_tag (q i) (A i))
    (Map.tagRead A q) fq.succ fu su hn (Codes.sweep p fa fn fu su fq)

end UnitaryQFT.Preprocessing.Wired.Printer
