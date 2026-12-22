import UnitaryQFT.Printer.Cache

/-! A uniform recursion on circuit descriptions. At each level we charge for reading and placing the preceding gate list. The widths are obtained by a separate pass whose running time does not include that list. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T : Frame} {n g : S → ℕ} {a b k f p : S → ℕ → ℕ}
    {X : S → ℕ → Type} [∀ i j, Reg (X i j)] [∀ i j, Key (Pos (X i j))]
    {c : ∀ i j, Circuit (X i j)} {e : ∀ i j, Pos (X i j) ≃ Fin (k i j)}

theorem generateLevels (fn : FastNat S n) (tn : Tiny S n)
    (ng : Narrow S g)
    (sz : ∀ i j, j ≤ n i → Size (c i j) (p i j))
    (cap : ∀ i j, j ≤ n i → f i j ≤ g i ∧ p i j ≤ g i)
    (price : Budget S (fun i => p i (n i)) g)
    (pins : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) → FastNat T (fun i => f (r i) (j i)) →
      FastNat T (fun i => k (r i) (j i)) ∧ Order T (fun i => e (r i) (j i)))
    (base : FastNat S (fun i => f i 0) ∧ Generates S (fun i => p i 0) (fun i => c i 0))
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) →
      FastNat T (fun i => f (r i) (j i)) →
      Generates T (fun i => p (r i) (j i)) (fun i => c (r i) (j i)) →
      FastNat T (fun i => f (r i) (j i+1)) ∧
        Generates T (fun i => p (r i) (j i+1)) (fun i => c (r i) (j i+1))) :
    FastNat S (fun i => f i (n i)) ∧
      Generates S (fun i => p i (n i)) (fun i => c i (n i)) := by
  have hn := generated_natural base step
  let tape (i : S) (j : ℕ) := encode (Wired.compile (c i j) (e i j))
  suffices Stored S g (fun i => f i (n i)) (fun i => (c i (n i)).aux) (fun i => tape i (n i)) by
    have d := pins (Along.id S) fn (fun _ => le_rfl) this.first
    exact ⟨this.first, Generates.restore d.2 d.1
      (fun i => hn i _ le_rfl) (fun i => sz i _ le_rfl) this.second (this.tape.compose price)⟩
  apply Stored.loop (p:=f) (q:=fun i j => (c i j).aux) (u:=tape) fn tn
  · have d := pins (Along.id S) (.const S 0) (fun _ => Nat.zero_le _) base.1
    exact (base.2.storage d.2 d.1 base.1).reprice (Budget.same fun i => (cap i 0 (Nat.zero_le _)).2)
  · intro T r l j _ hj
    have v := ng.pull l.toOver
    exact ⟨v.le (fun i => (cap _ _ (hj i)).1),
      v.le (fun i => (sz _ _ (hj i)).space.trans (cap _ _ (hj i)).2)⟩
  · exact fun _ _ => rfl
  · intro T r l j fj hj fa fb t
    have d := pins l fj (fun i => (hj i).le) fa
    have prev := Generates.restore (c:=fun i => c (r i) (j i)) d.2 d.1
      (fun i => hn _ _ (hj i).le) (fun i => sz _ _ (hj i).le) fb (t.scale _)
    have next := step l fj hj fa prev
    have w := pins l fj.succ hj next.1
    exact (next.2.storage w.2 w.1 next.1).reprice (Budget.same fun i => (cap _ _ (hj i)).2)

theorem Generates.iterate (fn : FastNat S n) (tn : Tiny S n)
    (ng : Narrow S g) (sz : ∀ i j, j ≤ n i → Size (c i j) (p i j))
    (cap : ∀ i j, j ≤ n i → p i j ≤ g i)
    (price : Budget S (fun i => p i (n i)) g)
    (pins : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) →
      FastNat T (fun i => k (r i) (j i)) ∧ Order T (fun i => e (r i) (j i)))
    (base : Generates S (fun i => p i 0) (fun i => c i 0))
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) →
      Generates T (fun i => p (r i) (j i)) (fun i => c (r i) (j i)) →
      Generates T (fun i => p (r i) (j i+1)) (fun i => c (r i) (j i+1))) :
    Generates S (fun i => p i (n i)) (fun i => c i (n i)) :=
  (generateLevels (f:=fun _ _ => 0) fn tn ng sz (fun i j h => ⟨Nat.zero_le _,cap i j h⟩)
    price (fun h _ t ht _ => pins h t ht) ⟨.const _ _,base⟩
    (fun h _ t ht _ prev => ⟨.const _ _,step h t ht prev⟩)).2

end UnitaryQFT.Preprocessing.Wired.Printer
