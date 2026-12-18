import LinearQFT.Control.Batches

/-! Generating the whole stream, including the first and last checks. -/

namespace LinearQFT.Control
open Assembly Blocks

variable {X : Type} {s : Scope X} {b n L h p B : X → ℕ} {d : ℕ}

theorem Known.copies (hl : Known s L) : Known s (fun a => Blocks.copies (L a)) :=
  hl.double.sub (Known.lit _ 1)

namespace RoundArgs

theorem finish (u : RoundArgs s p h d) (hB : Known s B) :
    Drives s (fun a => release (p a) (h a) (B a)) (effort p h) := by
  have hy := RowArgs.bank (b := fun a => parity (B a)) hB.parity (Known.lit _ 0)
  have hz := RowArgs.bank (b := fun a => parity (B a)) hB.parity u.rows
  exact Drives.input (Queries.release hy hz u.word u.rows u.width u.fits)

theorem start (u : RoundArgs s p h d) :
    Drives s (fun a => fixed (seedTape (bank false 0) (bank false (h a)) (p a) (h a)))
      (fun a => h a*(p a*(p a+1)+1)) := by
  have ho : Known s (fun _ => false.toNat) := Known.lit _ 0
  have hy := RowArgs.bank (b := fun _ => false) ho (Known.lit _ 0)
  have hz := RowArgs.bank (b := fun _ => false) ho u.rows
  exact (Writes.seed hy hz u.word u.rows u.room).drives

theorem all (u : RoundArgs s (fun a => 2*b a) h d)
    (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hl : Known s L) (hB : Known s B) (w D : ℕ) :
    Drives s (fun a => streamTraces (2*b a) (h a) w d D (s a).table (B a)
      false (jobs data (l a))) (fun a => B a*(h a*(2*b a+1)+1)+h a*(2*b a+1)) := by
  have he := u.ext (t := loop s B) (f := Sigma.fst) (ScopeExt.inside _ _)
    (fun _ => rfl) (fun _ => rfl)
  have hh := he.generate (fun j => l j.1) (hb.inside B) (hn.inside B) (hl.copies.inside B)
    (Known.index s B) w D
  have hc := Drives.each (g := effort (fun a => 2*b a) h) hB hh
  apply (hc.seq (u.finish hB)).change
  exact fun a => (stages_zero (2*b a) (h a) w d D (s a).table (jobs data (l a)) (B a)).symm

end RoundArgs

def runEffort (p h B : ℕ) := h*(p*(p+1)+1)+(B*(h*(p+1)+1)+h*(p+1))

theorem RoundArgs.run (u : RoundArgs s (fun a => 2*b a) h d)
    (l : ∀ a, Layout (b a) (n a) (L a)) (hb : Known s b) (hn : Known s n)
    (hl : Known s L) (hB : Known s B) (w D : ℕ) :
    Drives s (fun a => runTraces (2*b a) (h a) w d D (s a).table (B a)
      (jobs data (l a))) (fun a => runEffort (2*b a) (h a) (B a)) :=
  u.start.seq (u.all l hb hn hl hB w D)

end LinearQFT.Control
