import UnitaryQFT.Printer.SortRecords
import UnitaryQFT.Order.Scan

/-! The printing loop doubles the distance between records after each pass. -/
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

variable {skip : ∀ i, A i → Bool} {v₁ : ∀ i, Read (A i) Bool}

theorem Codes.spread (e : Order S o) (fa : FastNat S a)
    (hy : ∀ i, Reads (v₁ i) (skip i)) (t : Map S v₁) (fn : FastNat S n) (fk : FastNat S k) :
    Codes S (fun i => spreadCode (o i) (hy i) (n i) (k i)) := by
  have C := (FastNat.const S 6).mul fa
  have G := ((((FastNat.const S (6*1)).add C).add C).add ((FastNat.const S 2042).mul fa)).succ
  unfold spreadCode
  apply Codes.weaken
  apply Codes.gather (Indexing.fin fn) e fa G
  intro T r l j hj
  apply Codes.select (e.pull l) (fa.pull l)
  · unfold Codes Code.read
    apply Plans.fromRead (orderBool T) (.const T 1)
    apply Map.access _ (t.pull l)
    exact ⟨fun s _ x => ((hj.pull s).pair x).inr _⟩
  · have H : Fast T (fun i => prior (j i) (k (r i))) := Fast.byValue (hj.val.sub (fk.pull l))
    unfold Codes Code.read
    exact Plans.fromRead (e.pull l) (fa.pull l) ⟨fun s _ x => ((H.pull s).pair x).inr _⟩
  · unfold Codes Code.read
    exact Plans.fromRead (e.pull l) (fa.pull l) ⟨fun s _ x => ((hj.pull s).pair x).inr _⟩

theorem Codes.scan (e : Order S o) (fa : FastNat S a)
    (hy : ∀ i, Reads (v₁ i) (skip i)) (t : Map S v₁)
    (fn : FastNat S n) (fu : FastNat S u) (su : Tiny S u) :
    Codes S (fun i => scanCode (o i) (hy i) (n i) (u i)) := by
  have G := (fn.mul fu.succ).mul ((FastNat.const S 19001).mul fa.succ)
  have E := e.array fa n
  have W := fn.mul fa
  apply Codes.iterate (z:=fun i j => scanCode (o i) (hy i) (n i) j)
    (u:=fun i _ => Wired.Order.arr (o i) (n i)) (v:=fun i _ => Wired.Order.arr (o i) (n i))
    fu su G.bits (fun _ _ h => Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.succ_le_succ h))) (Budget.id S _)
  · intro T r l j fj hj
    exact ⟨W.pull l,E.pull l,W.pull l,E.pull l⟩
  · simp only [scanCode]
    apply Codes.weaken
    exact Codes.shuffle e fa fn (Map.refl S _)
  · intro T r l j fj hj prev
    simp only [scanCode]
    apply Codes.weaken
    have H := (FastNat.const T 2).power fj ((su.pull l.toOver).le (fun i => (hj i).le))
    exact prev.thenDo (Codes.spread (e.pull l) (fa.pull l) (fun i => hy (r i)) (t.pull l)
      (fn.pull l) H) (E.pull l) (W.pull l)

end UnitaryQFT.Preprocessing.Wired.Printer
