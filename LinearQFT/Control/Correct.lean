import LinearQFT.Control.Make

/-!
The estimate is a function of the two measured rows. We account for the
decoder even on inputs for which it does not recover the true labels.
-/

namespace LinearQFT.Control
open Assembly DecodeRAM Factory Resource

variable {X Y : Type} {s : Scope X} {t : Scope Y} {p h : X → ℕ} {x y : X → Row}
  {d D : ℕ}

structure RoundArgs (s : Scope X) (p h : X → ℕ) (d : ℕ) : Prop where
  word : Known s p
  rows : Known s h
  pos : ∀ a, 0 < p a
  nonempty : ∀ a, 0 < h a
  room : ∀ a, p a+1 ≤ (s a).width
  three : ∀ a, 3 ≤ (s a).width
  capacity : ∀ a, 4*h a ≤ (s a).width
  col : ∀ a (i : Fin (4*h a)) (j : Fin d), (s a).table .col i j < 2^(s a).width

def effort (p h : X → ℕ) := fun a => h a*(p a+1)

namespace RoundArgs

theorem batch (u : RoundArgs s p h d) : Known s (fun a => 4*h a) := u.rows.times 4

theorem width (u : RoundArgs s p h d) (a : X) : p a ≤ (s a).width :=
  (Nat.le_succ _).trans (u.room a)

theorem fits (u : RoundArgs s p h d) (a : X) : h a ≤ (s a).width := by
  have := u.capacity a
  omega

theorem recv (u : RoundArgs s p h d) (r : X → Sensor) :
    RoundArgs (received s r) (fun j => p j.1) (fun j => h j.1) d :=
  ⟨received_ext _ _ u.word,received_ext _ _ u.rows,fun j => u.pos j.1,fun j => u.nonempty j.1,
   fun j => u.room j.1,fun j => u.three j.1,fun j => u.capacity j.1,fun j => u.col j.1⟩

theorem swap (u : RoundArgs s p h d) (hx : RowArgs s x) :
    Writes s (fun a => swapGroup (x a) (p a) (4*h a)) (effort p h) := by
  apply (Writes.swapRow hx u.word u.batch).scale 4
  intro a
  dsimp [effort]
  rw [mul_assoc]; omega

theorem pass (u : RoundArgs s p h d) (hx : RowArgs s x) (hy : RowArgs s y) :
    Writes s (fun a => passTape (x a) (y a) (p a) (listing (4*h a) d (s a).table))
      (effort p h) := by
  apply (Writes.pass hx hy u.word u.batch (Known.lit _ d) u.col u.three).scale (4*(d+1))
  intro a
  dsimp [effort]
  nlinarith [Nat.zero_le (h a*p a)]

theorem repair (u : RoundArgs s p h d) (hx : RowArgs s x) (D : ℕ)
    (z : ∀ a, Checks (p a) (h a))
    (h1 : ∀ a, (s a).rows 1 = packRow (z a).1)
    (h2 : ∀ a, (s a).rows 0 = packRow (z a).2) :
    Drives s (fun a => fixed (fixGroup (x a) (compactCompute (s a).table d D (z a)))) (effort p h) := by
  let v := fun a => compactCompute (s a).table d D (z a)
  let r := fun a => packRow (v a)
  have he : ScopeExt s (after s r) id := ScopeExt.push s r
  have hh := packed_values s v
  have hf := Writes.repairRow (z := v) (hx.ext he) (he u.word) (he u.batch)
    hh.1 hh.2 (s := after s r) (fun i => u.width i) (fun i => u.three i)
  have hs : (fun a => (s a).decoded (p a) (h a) d D) = after s r := by
    funext a
    simp [State.decoded,h1,h2,after,r,v]
  have hw := Drives.decode u.word u.rows d D u.width u.pos u.nonempty u.fits
    (hs.symm ▸ hf.drives : Drives (fun a => (s a).decoded (p a) (h a) d D)
      (fun a => fixed (fixGroup (x a) (v a))) (fun a => 4*h a*(p a+1)))
  apply hw.scale 5
  intro a
  dsimp [effort]
  rw [mul_assoc]; omega

end RoundArgs
end LinearQFT.Control
