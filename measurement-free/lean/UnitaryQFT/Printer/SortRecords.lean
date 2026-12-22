import UnitaryQFT.Printer.MergeRecords
import UnitaryQFT.Order.Route

/-! The sorting program reuses the preceding stage and generates one new merge per level. -/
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

open UnitaryQFT.Encoding Batch Voting.Sort
variable {key : ∀ i, A i → Word (q i)} {read : ∀ i, Read (A i) (Word (q i))}
  {j : ∀ i, Fin (n i)}
theorem Codes.sortNext (e : Order S o) (fa : FastNat S a)
    (hy : ∀ i, Reads (read i) (key i)) (t : Map S read) (fq : FastNat S q)
    (f : FastNat S u) (s : Tiny S u)
    (hn : ∀ i, n i = 2^(u i+1))
    (prev : Codes S (fun i => (sortAll (o i) (hy i) (u i) rfl).code)) :
    Codes S (fun i => (sortAll (o i) (hy i) (u i+1) (hn i)).code) := by
  have he : n = fun i => 2^(u i)+2^(u i) := funext (fun i => by rw [hn,pow_succ,mul_two])
  subst n
  have C := (FastNat.const S 2).power f s
  simp only [sortAll,Routine.weaken,sortStep]
  apply Codes.weaken
  apply Codes.weaken
  apply Codes.thenDo _ _ (e.array fa _) ((C.add C).mul fa)
  · apply Codes.halves e fa C prev
    apply Codes.thenDo prev _ (e.array fa _) (C.mul fa)
    apply Codes.shuffle e fa C
    constructor
    intro T r l j hj
    exact Fast.byValue ((C.pull l).sub hj.val.succ)
  · apply Codes.merge e fa hy t fq f.succ s.inc

theorem Codes.sort (e : Order S o) (fa : FastNat S a)
    (hy : ∀ i, Reads (read i) (key i)) (t : Map S read) (fq : FastNat S q)
    (f : FastNat S u) (s : Tiny S u)
    (hn : ∀ i, n i = 2^u i) :
    Codes S (fun i => (sortAll (o i) (hy i) (u i) (hn i)).code) := by
  have he : n = fun i => 2^u i := funext hn
  subst n
  have G := (((FastNat.const S 2).power f s).mul (f.succ.pow 2)).mul (fq.mergePrice fa)
  apply Codes.iterate (z:=fun i j => (sortAll (o i) (hy i) j rfl).code)
    (u:=fun i j => Wired.Order.arr (o i) (2^j)) (v:=fun i j => Wired.Order.arr (o i) (2^j))
    f s G.bits _ (Budget.id S _)
  · intro T r l j fj hj
    have H := (FastNat.const T 2).power fj ((s.pull l.toOver).le hj)
    have W := H.mul (fa.pull l)
    have E := (e.pull l).array (fa.pull l) (fun i => 2^j i)
    exact ⟨W,E,W,E⟩
  · simp only [sortAll,trivialStage]
    apply Codes.weaken
    · exact Codes.shuffle e fa (.const S 1) (Map.refl S _)
    · intro i; unfold Wired.Order.mergePrice; norm_num; omega
  · intro T r l j fj hj prev
    exact Codes.sortNext (e.pull l) (fa.pull l) (fun i => hy (r i)) (t.pull l)
      (fq.pull l) fj ((s.pull l.toOver).le (fun i => (hj i).le)) (fun _ => rfl) prev
  · intro i j hj
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
      (Nat.pow_le_pow_left (Nat.succ_le_succ hj) 2))

end UnitaryQFT.Preprocessing.Wired.Printer
