import LinearQFT.Control.Arithmetic

/-! Generating the retained controlled phases by distance, in O(p(w+1))
word operations. No dense matrix or list of omitted pairs is constructed. -/

namespace LinearQFT.Control
open Assembly Resource

def atDistance (x y : Span) (p i r : ℕ) :=
  if i+r < p then phasePair p x y (i,p-1-(i+r)) else []

theorem filter_flatten {I : Type} (l : List I) (f : I → Tape) (b : I → Bool) :
    (l.filter b).flatMap f = l.flatMap (fun i => if b i then f i else []) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases h : b i <;> simp [h,ih]

theorem band_loop (x y : Span) (p w : ℕ) :
    (List.finRange p).flatMap (fun i : Fin p => (List.finRange w).flatMap
      (fun r : Fin w => atDistance x y p i r)) = bandTape x y p w := by
  rw [bandTape,phases,List.flatMap_map,candidates,filter_flatten]
  change _ = ((List.range p).flatMap fun i => (List.range w).map (Prod.mk i)).flatMap _
  rw [← List.map_coe_finRange,← List.map_coe_finRange,List.flatMap_assoc,List.flatMap_map]
  simp only [List.flatMap_map,decide_eq_true_eq,atDistance]

namespace Writes

variable {X : Type} {s : Scope X} {p i r w : X → ℕ} {x y : X → Span}

theorem weight (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hi : Known s i) (hr : Known s r) (hw : ∀ a, p a+1 ≤ (s a).width) :
    Constant s (fun a => atDistance (x a) (y a) (p a) (i a) (r a)) := by
  let j := fun a => p a-1-(i a+r a)
  have hj : Known s j := (hp.sub (.lit _ 1)).sub (hi.add hr)
  apply branch (c := fun a => i a+r a < p a) ((hi.add hr).lt hp)
  · let U := {a // i a+r a < p a}
    let f := fun a : U => a.val
    let z := fun a : U => (2 : Word (p (f a)))^(i (f a)+j (f a))
    have hh (a : U) : i (f a)+j (f a) ≤ (s (f a)).width := by
      have := hw a.val
      have := a.property
      unfold f j
      omega
    have hz : Known (fun a => s (f a)) (fun a => (z a).val) := by
      apply ((((hi.add hj).pull f).pow hh).low (hp.pull f) (fun a => (hw _).trans' (by omega))).change
      intro a
      rw [← ZMod.val_natCast]
      simp [z]
    apply (controlled (z := z) ((hx.get hi).pull f) ((hy.get hj).pull f)
      (hp.pull f) hz (fun _ => hw _)).change
    intro a
    rw [atDistance,if_pos a.property]
    rfl
  · apply (nil _).change
    intro a
    rw [atDistance,if_neg a.property]

theorem band (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : Known s w) (hc : ∀ a, p a+1 ≤ (s a).width) :
    Writes s (fun a => bandTape (x a) (y a) (p a) (w a)) (fun a => p a*(w a+1)) := by
  let w' := fun i : Steps p => w i.1
  have hh := weight ((hx.inside p).inside w') ((hy.inside p).inside w') ((hp.inside p).inside w')
    ((Known.index s p).inside w') (Known.index (loop s p) w') (fun a => hc a.1.1)
  have hi := times (hw.inside p) false hh
  exact (each (g := w) hp false hi).change (fun a => band_loop (x a) (y a) (p a) (w a))

theorem raw (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : Known s w) (hc : ∀ a, p a+1 ≤ (s a).width) :
    Writes s (fun a => rawTape (x a) (y a) (p a) (w a)) (fun a => p a*(w a+1)) := by
  have he (a : X) : p a ≤ p a*(w a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  exact (((spreadWord hx hp).thenDo (spreadWord hy hp)).mono he).thenDo (band hx hy hp hw hc)

theorem fresh {z : ∀ a, Pair (p a)} (hx : Located s x) (hy : Located s y) (hp : Known s p)
    (hw : Known s w) (h1 : Known s (fun i => (z i).1.val))
    (h2 : Known s (fun i => (z i).2.val)) (hc : ∀ a, p a+1 ≤ (s a).width)
    (h3 : ∀ i, 3 ≤ (s i).width) :
    Writes s (fun a => freshTape (x a) (y a) (w a) (z a)) (fun a => p a*(w a+1)) :=
  (raw hx hy hp hw hc).thenDo
    ((twirl (u := z) hx hy hp h1 h2 (fun i => (Nat.le_succ _).trans (hc i)) h3).mono
      (fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

end Writes
end LinearQFT.Control
