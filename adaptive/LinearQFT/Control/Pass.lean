import LinearQFT.Control.Group

/-!
The graph is read directly from the column table. Walking down both
loop counters realizes the reverse order used by the quantum network.
-/

namespace LinearQFT.Control
open Assembly DecodeRAM Decoder

theorem pass_loop (x y : Row) (p m d : ℕ) (a : Mem) :
    (List.finRange m).reverse.flatMap (fun i : Fin m =>
      (List.finRange d).reverse.flatMap (fun k : Fin d =>
        edgeTape x y p (i.val,a .col i.val k.val))) = passTape x y p (listing m d a) := by
  simp only [passTape,listing,List.reverse_flatMap,List.flatMap_assoc,
    Function.comp_apply,← List.map_reverse,List.flatMap_map]

theorem column_lt {m h d : ℕ} {a : Mem} {G : Graph m h}
    (ht : Tables G a) (hr : G.Regular d) (i : Fin m) (k : Fin d) : a .col i k < h := by
  have hk : k.val < (G.col i).card := by rw [hr i]; exact k.isLt
  have hh := ht.col i ⟨k.val,hk⟩
  rw [show a .col i k = _ from hh]
  exact Fin.isLt _

variable {X : Type} {s : Scope X} {x y : X → Row} {p m d i j : X → ℕ}

theorem Known.column (hi : Known s i) (hj : Known s j)
    (ht : ∀ a, (s a).table .col (i a) (j a) < 2 ^ (s a).width) :
    Known s (fun a => (s a).table .col (i a) (j a)) := by
  apply (hi.binary hj .col).change
  exact fun a => Nat.mod_eq_of_lt (ht a)

namespace Writes

theorem pass (hx : RowArgs s x) (hy : RowArgs s y) (hp : Known s p)
    (hm : Known s m) (hd : Known s d)
    (ht : ∀ a (i : Fin (m a)) (j : Fin (d a)), (s a).table .col i j < 2^(s a).width)
    (h3 : ∀ a, 3 ≤ (s a).width) :
    Writes s (fun a => passTape (x a) (y a) (p a) (listing (m a) (d a) (s a).table))
      (fun a => m a*(d a*(p a+1)+1)) := by
  let r := fun j : Steps m => d j.1
  let t := loop (loop s m) r
  have hs : ScopeExt s t (fun j => j.1.1) :=
    ScopeExt.trans (ScopeExt.inside s m) (ScopeExt.inside _ r)
  have hi := (Known.index s m).inside r
  have hk := Known.index (loop s m) r
  have hc := hi.column hk (fun a => ht a.1.1 a.1.2 a.2)
  have ha := hx.resolve hs hi
  have hb := hy.resolve hs hc
  have hw (a : Steps r) : 3 ≤ (t a).width := h3 a.1.1
  have he := (adder ha.left hb.left (hs hp) hw).thenDo (subtract hb.right ha.right (hs hp) hw)
  have hh := each (g := fun j : Steps m => p j.1) (hd.inside m) true he
  apply (each (g := fun a => d a*(p a+1)) hm true hh).change
  exact fun a => pass_loop (x a) (y a) (p a) (m a) (d a) (s a).table

theorem reverseBits {v : X → Span} (hv : Located s v) (hp : Known s p) :
    Writes s (fun a => reverseWord (v a) (p a)) p := by
  let n := fun i => p i / 2
  have hi := Known.index s n
  have hj := ((hp.inside n).sub (Known.lit _ 1)).sub hi
  have hh := times hp.half false (swap ((hv.inside n).get hi) ((hv.inside n).get hj))
  apply (hh.mono (h := p) (fun _ => Nat.div_le_self _ _)).change
  intro i
  rw [reverseWord,reversePart,← List.map_coe_finRange,List.flatMap_map]
  rfl

end Writes
end LinearQFT.Control
