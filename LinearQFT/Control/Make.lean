import LinearQFT.Control.Sequence

/-! Generating the randomization and the first part of a round. -/

namespace LinearQFT.Control
open Assembly Factory Resource

variable {X : Type} {s : Scope X} {x : X → Row} {p m : X → ℕ}

theorem Drives.make (hx : RowArgs s x) (hp : Known s p) (hm : Known s m) (w : ℕ)
    (hc : ∀ a, p a+1 ≤ (s a).width) (h3 : ∀ a, 3 ≤ (s a).width)
    (hr : ∀ a, m a ≤ (s a).width) :
    Drives s (fun a => traceOf (makeTape (p := p a) (m := m a) (x a) w))
      (fun a => m a*(p a+1)) := by
  let r := fun a => Sensor.toss (p a) (m a)
  let t := received s r
  let g := fun a => m a*(p a*(w+1)+1)
  have he : ScopeExt s t Sigma.fst := received_ext s r
  have hh := packed_values (n := fun a : Replies r => m a.1) (a := fun i => p i.1)
    (fun a => s a.1) (fun a => a.2)
  have hf := Writes.freshRow (s := t) (z := fun a : Replies r => a.2) (hx.ext he)
    (he hp) (he hm) (Known.lit _ w) hh.1 hh.2 (fun a => hc a.1) (fun a => h3 a.1)
  have hw := Writes.clearRow (hx.ext he) (he hp) (he hm)
  have hg (a : Replies r) : m a.1*(p a.1+1) ≤ g a.1 := by
    unfold g
    apply Nat.mul_le_mul_left
    nlinarith
  have hu := (hw.mono hg).thenDo hf
  let body := fun a (z : Wires (p a) (m a)) =>
    clear (group (x a) (p a) (m a)) (groupOrder (p a) (m a)) ++ newGroup (x a) w z
  have hq : Queries s r := Queries.toss hp hm (fun i => (Nat.le_succ _).trans (hc i)) hr
  have hs := Drives.reply (q := r) (t := body) (g := g) hq hu
  apply hs.scale (w+2)
  intro a
  change g a + m a*(p a+1) ≤ _
  dsimp [g]
  nlinarith

end LinearQFT.Control
