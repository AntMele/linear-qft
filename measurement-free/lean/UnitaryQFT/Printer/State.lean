import UnitaryQFT.Printer.Iteration

/-! One iteration carries two widths and a gate list. Running the projected program computes both widths without materializing the list. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

variable {S T U : Frame} {r : T → S} {k n g h a b : S → ℕ} {z : S → Cell}
  {p q : S → ℕ → ℕ} {u : S → ℕ → Cell}

structure Stored (S : Frame) (g a b : S → ℕ) (z : S → Cell) : Prop where
  first : FastNat S a
  second : FastNat S b
  tape : Builds S g z

def bundle (p q : ℕ) (t : Cell) : Cell := .pair (.num p) (.pair (.num q) t)

theorem Stored.encode (w : Stored S g a b z) :
    Builds S g (fun i => bundle (a i) (b i) (z i)) :=
  (w.first.quick.scale _).pair ((w.second.quick.scale _).pair w.tape)

theorem Stored.reprice (w : Stored S g a b z) (v : Budget S h g) :
    Stored S h a b z := ⟨w.first,w.second,w.tape.compose v⟩

theorem Stored.trim (w : Stored S g a b z) (v : Over T S r)
    (x : ∀ i, shape (T.input i) = shape (S.input (r i))) :
    Quick T (fun i => bundle (a (r i)) (b (r i)) (.tape [])) :=
  (w.first.erase v x).quick.pair
    ((w.second.erase v x).quick.pair ⟨.empty,fun _ => rfl,Tiny.const T 1⟩)

theorem Stored.loop (fn : FastNat S n) (tn : Tiny S n)
    (start : Stored S g (fun i => p i 0) (fun i => q i 0) (fun i => u i 0))
    (bounds : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) →
      Narrow T (fun i => p (r i) (j i)) ∧ Narrow T (fun i => q (r i) (j i)))
    (tap : ∀ i j, shape (u i j) = .tape [])
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) →
      FastNat T (fun i => p (r i) (j i)) → FastNat T (fun i => q (r i) (j i)) →
      Quick T (fun i => u (r i) (j i)) →
      Stored T (fun i => g (r i)) (fun i => p (r i) (j i+1)) (fun i => q (r i) (j i+1))
        (fun i => u (r i) (j i+1))) :
    Stored S g (fun i => p i (n i)) (fun i => q i (n i)) (fun i => u i (n i)) := by
  let full (i : S) (j : ℕ) := bundle (p i j) (q i j) (u i j)
  let brief (i : S) (j : ℕ) := bundle (p i j) (q i j) (.tape [])
  let F := S.atLevel n full
  let D := S.atLevel n brief
  have l : Along F S Sigma.fst := Along.level
  have v := bounds l (levelValue fn) (fun i => i.2.isLt.le)
  have read := (Quick.input F).right.right
  have next := step l (levelValue fn) (fun i => i.2.isLt) ⟨read.left,v.1⟩
    ⟨read.right.left,v.2⟩ read.right.right
  have he (i : D) : shape (D.input i) = shape (F.input i) := by
    simp only [F,D,Frame.atLevel,full,brief,bundle,shape,tap,Cell.tape]
  have rv : Over D F (fun i => i) := ⟨fun _ => rfl,fun _ => rfl⟩
  have quick := Builds.loop (z:=brief) fn tn (start.trim (Along.id S).toOver (fun _ => rfl))
    (next.trim rv he)
  have all := Builds.loop (z:=full) fn tn start.encode next.encode
  have be := bounds (Along.id S) fn (fun _ => le_rfl)
  exact ⟨⟨quick.left,be.1⟩,⟨quick.right.left,be.2⟩,all.right.right⟩

end UnitaryQFT.Preprocessing.Wired.Printer
