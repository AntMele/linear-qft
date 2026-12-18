import LinearQFT.Control.Slice

/-! Generating the linear-length word operations. -/

namespace LinearQFT.Control.Writes
open Assembly Resource

variable {X : Type} {s : Scope X} {v : X → Slice} {x y : X → Span}
  {p : X → ℕ} {z : ∀ i, Word (p i)}

theorem clearWord (hx : Located s x) (hp : Known s p) :
    Writes s (fun i => clear (word (x i) (p i)) (List.finRange (p i))) p := by
  apply (times hp false (reset ((hx.inside p).get (Known.index s p)))).change
  intro i
  simp [repeatTape,Kernel.indices,clear,List.map_eq_flatMap]
  rfl

theorem spreadWord (hx : Located s x) (hp : Known s p) :
    Writes s (fun i => spread (x i) (p i)) p :=
  times hp false (had ((hx.inside p).get (Known.index s p)))

theorem plus (hp : Known s p) : Writes s (fun i => plusTape (p i)) p :=
  (clearWord (Located.fixed s transfer) hp).thenDo (spreadWord (Located.fixed s transfer) hp)

theorem padded (hv : SliceArgs s v) (hy : Located s y) (hp : Known s p)
    (h3 : ∀ i, 3 ≤ (s i).width) : Writes s (fun i => paddedAdd (p i) (v i).get (y i)) p := by
  have hc := copySlice hv (Located.fixed s padding) hp
  exact (clearWord (Located.fixed s padding) hp).thenDo
    ((hc.thenDo (adder (Located.fixed s padding) hy hp h3)).thenDo hc)

theorem bumpWord (hy : Located s y) (hp : Known s p) (hz : Known s (fun i => (z i).val))
    (h3 : ∀ i, 3 ≤ (s i).width) : Writes s (fun i => bump (y i) (z i)) p := by
  have hc := copyValue (z := z) hz (Located.fixed s padding) hp
  exact (clearWord (Located.fixed s padding) hp).thenDo
    ((hc.thenDo (adder (Located.fixed s padding) hy hp h3)).thenDo hc)

theorem swapWord (hx : Located s x) (hy : Located s y) (hp : Known s p) :
    Writes s (fun i => swapWords (x i) (y i) (p i)) p := by
  have h1 := copySlice (SliceArgs.full hx hp) hy hp
  have h2 := copySlice (SliceArgs.full hy hp) hx hp
  exact (h1.thenDo h2).thenDo h1

theorem clock (hy : Located s y) (hp : Known s p) (hz : Known s (fun i => (z i).val))
    (hw : ∀ i, p i ≤ (s i).width) : Writes s (fun i => clockTape (y i) (z i)) p :=
  gradient (z := z) (SliceArgs.full hy hp) hz hp hw

theorem twirl {u : ∀ i, Pair (p i)} (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (h1 : Known s (fun i => (u i).1.val)) (h2 : Known s (fun i => (u i).2.val))
    (hw : ∀ i, p i ≤ (s i).width) (h3 : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun i => randomizeTape (x i) (y i) (u i)) p := by
  let z1 := fun i => (u i).1
  let z2 := fun i => (u i).2
  exact (((clock (z := z1) hy hp h1 hw).thenDo
    (bumpWord (z := z1) hx hp h1 h3)).thenDo (bumpWord (z := z2) hy hp h2 h3)).thenDo
    (clock (z := z2) hx hp h2 hw)

theorem correct {u : ∀ i, Pair (p i)} (hy : Located s y) (hp : Known s p)
    (h1 : Known s (fun i => (u i).1.val)) (h2 : Known s (fun i => (u i).2.val))
    (hw : ∀ i, p i ≤ (s i).width) (h3 : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun i => repair (y i) (u i)) p :=
  (clock (z := fun i => -(u i).1) hy hp (h1.neg (z := fun i => (u i).1) hp hw) hw).thenDo
    (bumpWord (z := fun i => -(u i).2) hy hp (h2.neg (z := fun i => (u i).2) hp hw) h3)

end LinearQFT.Control.Writes
