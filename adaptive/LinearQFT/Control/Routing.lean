import LinearQFT.Control.Stream

/-! Generating the final wire permutation and all addressed records. -/

namespace LinearQFT.Control
open Assembly Blocks Uniform

theorem chain_fixed (n : ℕ) (f : Fin n → Tape) :
    chain n (fun i => fixed (f i)) = fixed ((List.finRange n).flatMap f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,ih,follow_fixed,List.finRange_succ,List.flatMap_cons,List.flatMap_map]

variable {X : Type} {s : Scope X} {b n L h i : X → ℕ} {d : ℕ}

namespace Drives

theorem invert (hb : Known s b) (hn : Known s n) (hi : Known s i) :
    Drives s (fun a => fixed (invertBlock data (b a) (n a) (i a))) b := by
  let v := fun a => b a*i a
  let t := fun a => (s a).bind (v a)
  have hr := (hn.bind v).sub (Known.bound s v)
  have hx := (Located.fixed t data).drop (hr.sub (hb.bind v))
  have hw := (Writes.reverseBits hx (hr.min (hb.bind v))).drives
  apply (product (g := b) hb hi (hw.mono (fun _ => min_le_right _ _))).scale 2
  intro a
  have := bit_length (b a)
  omega

theorem routing (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hl : Known s L) :
    Drives s (fun a => fixed (routingTape data (l a))) (fun a => L a*(b a+1)+n a) := by
  have hh := each (g := b) hl (invert (hb.inside L) (hn.inside L) (Known.index s L))
  have hh' := (Writes.reverseBits (Located.fixed s data) hn).drives
  apply (hh.seq hh').change
  intro a
  have he := chain_fixed (L a) (fun i => invertBlock data (b a) (n a) i.val)
  rw [invert_loop data (l a)] at he
  rw [repeatTraces,he,follow_fixed,routingTape]

end Drives

def totalEffort (n b L h : ℕ) :=
  runEffort (2*b) h (divide (copies L) (2*h)) + (L*(b+1)+n)

theorem RoundArgs.full (u : RoundArgs s (fun a => 2*b a) h d)
    (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hl : Known s L) (hB : Known s (fun a => divide (copies (L a)) (2*h a))) (w D : ℕ) :
    Drives s (fun a => fullTraces (l a) (h a) w d D (s a).table)
      (fun a => totalEffort (n a) (b a) (L a) (h a)) :=
  (u.run l hb hn hl hB w D).seq (Drives.routing l hb hn hl)

end LinearQFT.Control
