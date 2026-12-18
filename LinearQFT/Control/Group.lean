import LinearQFT.Control.Rows

/-! Generating the whole batch one pair of words at a time. -/

namespace LinearQFT.Control
open Assembly Factory Resource

theorem clear_cell (a : Cell) (p : ℕ) :
    clear (cell a p) (pairOrder p) =
      clear (word a.1 p) (List.finRange p) ++ clear (word a.2 p) (List.finRange p) := by
  simp only [clear,pairOrder,bothLists,List.map_append,List.map_map]
  rfl

theorem clear_group (a : Row) (p m : ℕ) :
    clear (group a p m) (groupOrder p m) =
      series m (fun i => clear (cell (a i) p) (pairOrder p)) := by
  change List.map _ ((List.finRange m).flatMap (fun i => (pairOrder p).map (Prod.mk i))) = _
  rw [List.map_flatMap]
  simp only [List.map_map]
  rfl

theorem clear_checks (x y : Row) (p h : ℕ) :
    clear (checks x y p h) (checkOrder p h) =
      clear (group x p h) (groupOrder p h) ++ clear (group y p h) (groupOrder p h) := by
  simp only [clear,checkOrder,bothLists,List.map_append,List.map_map]
  rfl

namespace Writes
variable {X : Type} {s : Scope X} {x y : X → Row} {p m w : X → ℕ}

theorem clearRow (hx : RowArgs s x) (hp : Known s p) (hm : Known s m) :
    Writes s (fun a => clear (group (x a) (p a) (m a)) (groupOrder (p a) (m a)))
      (fun a => m a*(p a+1)) := by
  have hc := hx.entries m
  have hh := (clearWord hc.left (hp.inside m)).thenDo (clearWord hc.right (hp.inside m))
  apply (each (g := p) hm false hh).change
  intro a
  simp only [clear_group,clear_cell]
  rfl

theorem swapRow (hx : RowArgs s x) (hp : Known s p) (hm : Known s m) :
    Writes s (fun a => swapGroup (x a) (p a) (m a)) (fun a => m a*(p a+1)) :=
  each (g := p) hm false (swapWord (hx.entries m).left (hx.entries m).right (hp.inside m))

theorem exactRow (hx : RowArgs s x) (hp : Known s p) (hm : Known s m)
    (hc : ∀ a, p a+1 ≤ (s a).width) :
    Writes s (fun a => exactGroup (x a) (p a) (m a)) (fun a => m a*(p a*(p a+1)+1)) :=
  each (g := fun a => p a*(p a+1)) hm false
    (raw (hx.entries m).left (hx.entries m).right (hp.inside m) (hp.inside m) (fun a => hc a.1))

theorem seed (hx : RowArgs s x) (hy : RowArgs s y) (hp : Known s p) (hm : Known s m)
    (hc : ∀ a, p a+1 ≤ (s a).width) :
    Writes s (fun a => seedTape (x a) (y a) (p a) (m a)) (fun a => m a*(p a*(p a+1)+1)) := by
  have hh := (clearRow hx hp hm).thenDo (clearRow hy hp hm)
  have he (a : X) : m a*(p a+1) ≤ m a*(p a*(p a+1)+1) := by
    apply Nat.mul_le_mul_left; nlinarith
  apply ((hh.mono he).thenDo ((exactRow hx hp hm hc).thenDo (exactRow hy hp hm hc))).change
  intro a
  rw [seedTape,clear_checks]

theorem freshRow {z : ∀ a, Wires (p a) (m a)}
    (hx : RowArgs s x) (hp : Known s p) (hm : Known s m) (hw : Known s w)
    (h1 : Known (loop s m) (fun i => (z i.1 i.2).1.val))
    (h2 : Known (loop s m) (fun i => (z i.1 i.2).2.val))
    (hc : ∀ a, p a+1 ≤ (s a).width) (h3 : ∀ a, 3 ≤ (s a).width) :
    Writes s (fun a => newGroup (x a) (w a) (z a)) (fun a => m a*(p a*(w a+1)+1)) :=
  each (g := fun a => p a*(w a+1)) hm false
    (fresh (z := fun i : Steps m => z i.1 i.2) (hx.entries m).left (hx.entries m).right
      (hp.inside m) (hw.inside m) h1 h2 (fun a => hc a.1) (fun a => h3 a.1))

theorem repairRow {z : ∀ a, Wires (p a) (m a)}
    (hx : RowArgs s x) (hp : Known s p) (hm : Known s m)
    (h1 : Known (loop s m) (fun i => (z i.1 i.2).1.val))
    (h2 : Known (loop s m) (fun i => (z i.1 i.2).2.val))
    (hc : ∀ a, p a ≤ (s a).width) (h3 : ∀ a, 3 ≤ (s a).width) :
    Writes s (fun a => fixGroup (x a) (z a)) (fun a => m a*(p a+1)) :=
  each (g := p) hm false (correct (u := fun i : Steps m => z i.1 i.2) (hx.entries m).right
    (hp.inside m) h1 h2 (fun a => hc a.1) (fun a => h3 a.1))

end Writes
end LinearQFT.Control
