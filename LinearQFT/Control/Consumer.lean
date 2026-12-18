import LinearQFT.Control.Sequence

/-! Address generation and feedback for the two consumers in Figure 2. -/

namespace LinearQFT.Control
open Assembly Resource

variable {X Y : Type} {s : Scope X} {t : Scope Y} {p a : X → ℕ}
  {c : X → Cell} {u v : X → Slice} {x : X → Span}

theorem SliceArgs.ext {f : Y → X} (hu : SliceArgs s u) (he : ScopeExt s t f) :
    SliceArgs t (fun j => u (f j)) := ⟨hu.start.ext he,he hu.width,he hu.shift⟩

namespace Drives

theorem coupling (hc : CellArgs s c) (hu : SliceArgs s u) (hv : SliceArgs s v)
    (hp : Known s p) (hw : ∀ i, p i ≤ (s i).width) (h3 : ∀ i, 3 ≤ (s i).width) :
    Drives s (fun i => traceOf (coupleTape (p := p i) (c i) (u i) (v i))) p := by
  let q := fun i => Sensor.pair (c i) (p i)
  let r := received s q
  have he : ScopeExt s r Sigma.fst := received_ext s q
  have hs : Queries s q := Queries.pair hc hp hw
  have hh (j : Replies q) : p j.1 ≤ (r j).width := hw j.1
  let z := fun j : Replies q => (j.2 : Pair (p j.1))
  have hz1 : Known r (fun j => (z j).1.val) :=
    ⟨.load 0 (.lit 0),fun _ => rfl⟩
  have hz2 : Known r (fun j => (z j).2.val) :=
    ⟨.load 0 (.lit 1),fun _ => rfl⟩
  have h1 := Writes.gradient (z := fun j => (z j).2) (hu.ext he) hz2 (he hp) hh
  have h2 := Writes.gradient (z := fun j => (z j).1) (hv.ext he) hz1 (he hp) hh
  let body := fun i (o : Pair (p i)) =>
    gradientTape (u i).get o.2 ++ gradientTape (v i).get o.1
  have ht := reply (q := q) (t := body) (g := p) hs (h1.thenDo h2)
  have hc' := (Writes.padded hu hc.left hp h3).thenDo (Writes.padded hv hc.right hp h3)
  apply (hc'.drives.thenDo (ht.scale 2 (fun i => by change p i + p i ≤ _; omega))).change
  intro i
  rw [follow_before]
  apply congrArg traceOf
  funext o
  simp only [coupleTape,body,q,Sensor.tape,List.append_assoc]

theorem back (hx : Located s x) (ha : Known s a) (hw : ∀ i, a i ≤ (s i).width)
    (h3 : ∀ i, 3 ≤ (s i).width) :
    Drives s (fun i => traceOf (returnTape (a := a i) (x i) transfer)) a := by
  let q := fun i => Sensor.meter transfer (a i)
  let r := received s q
  have he : ScopeExt s r Sigma.fst := received_ext s q
  have hs : Queries s q := Queries.meter (Located.fixed s transfer) ha hw
  let z : ∀ j : Replies q, Word (a j.1) := fun j => j.2
  have hz : Known r (fun j => (z j).val) := ⟨.load 0 (.lit 0),fun _ => rfl⟩
  have hn := hz.neg (z := z) (he ha) (fun j => hw j.1)
  have hf := Writes.bumpWord (z := fun j => -(z j)) (hx.ext he) (he ha) hn (fun j => h3 j.1)
  have ht := reply (q := q) (t := fun i (z : Word (a i)) => bump (x i) (-z)) (g := a) hs hf
  have hh := Writes.swapWord hx (Located.fixed _ transfer) ha
  apply (hh.drives.thenDo (ht.scale 2 (fun i => by change a i + a i ≤ _; omega))).change
  intro i
  rw [follow_before]
  apply congrArg traceOf
  funext o
  simp only [returnTape,q,Sensor.tape,List.append_assoc]

theorem transform (hc : CellArgs s c) (hx : Located s x) (ha : Known s a)
    (hp : Known s p) (ha' : ∀ i, a i ≤ p i)
    (hw : ∀ i, p i ≤ (s i).width) (h3 : ∀ i, 3 ≤ (s i).width) :
    Drives s (fun i => traceOf (blockTape (a := a i) (p := p i) (x i) (c i))) p := by
  have hu : SliceArgs s (fun i => blocks (x i) (a i) (p i)) := ⟨hx,ha,hp.sub ha⟩
  have hv : SliceArgs s (fun i => temp (a i)) := SliceArgs.full (Located.fixed _ transfer) ha
  have h1 := (Writes.plus ha).drives.mono ha'
  have h2 := coupling hc hu hv hp hw h3
  have h3' := (back hx ha (fun i => (ha' i).trans (hw i)) h3).mono ha'
  apply ((h1.thenDo h2).thenDo h3').change
  intro i
  rw [follow_before,follow_pair]
  rfl

end Drives
end LinearQFT.Control
