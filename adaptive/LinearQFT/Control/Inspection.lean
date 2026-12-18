import LinearQFT.Control.Correct

/-!
The first readout is saved while the two halves are swapped. After
the second readout we swap them back, decode and correct in place.
-/

noncomputable section
namespace LinearQFT.Control
open Assembly DecodeRAM Factory Resource

def lastRead (x y : Row) (d D : ℕ) (a : Mem) {p h : ℕ} (u v : Wires p h) :=
  swapGroup x p (4*h) ++ inspectTape x y (4*h) d a v ++ swapGroup x p (4*h) ++
    fixGroup x (compactCompute a d D (u,v))

variable {X : Type} {s : Scope X} {p h : X → ℕ} {x y z : X → Row} {d : ℕ}

namespace RoundArgs

theorem last (u : RoundArgs s p h d) (hx : RowArgs s x) (hy : RowArgs s y) (D : ℕ)
    (v : ∀ a, Wires (p a) (h a)) (hv : ∀ a, (s a).rows 0 = packRow (v a)) :
    Drives s (fun a => traceOf (lastRead (x a) (y a) d D (s a).table (v a)))
      (effort p h) := by
  let r := fun a => Sensor.check (y a) (p a) (h a)
  have he : ScopeExt s (received s r) Sigma.fst := received_ext _ _
  have hr : Queries s r := Queries.check hy u.word u.rows u.width u.fits
  have hh := u.recv r
  let out := fun a (w : Wires (p a) (h a)) =>
    swapGroup (x a) (p a) (4*h a) ++ fixGroup (x a) (compactCompute (s a).table d D (v a,w))
  have ht := hh.repair (hx.ext he) D (fun j => (v j.1,j.2)) (fun j => hv j.1) (fun _ => rfl)
  have hf := (hh.swap (hx.ext he)).drives.thenDo ht
  have ho : Drives (received s r) (fun j => fixed (out j.1 j.2)) (fun j => effort p h j.1) :=
    hf.change (fun _ => follow_fixed _ _)
  have hs := Drives.feedback (q := r) (t := out) (g := effort p h) hr ho
  have hi := ((u.swap hx).thenDo (u.pass hx hy)).drives
  apply (hi.thenDo (hs.scale 2 (fun a => by
    change effort p h a + effort p h a ≤ _
    omega))).change
  intro a
  rw [follow_before]
  apply congrArg traceOf
  funext w
  simp only [lastRead,inspectTape,out,r,Sensor.tape,List.append_assoc]

theorem corrections (u : RoundArgs s p h d) (hx : RowArgs s x) (hy : RowArgs s y)
    (hz : RowArgs s z) (D : ℕ) :
    Drives s (fun a => Assembly.corrections (x a) (y a) (z a) (p a) (h a) d D (s a).table)
      (effort p h) := by
  let r := fun a => Sensor.check (y a) (p a) (h a)
  have he : ScopeExt s (received s r) Sigma.fst := received_ext _ _
  have hr : Queries s r := Queries.check hy u.word u.rows u.width u.fits
  have hh := (u.recv r).last (hx.ext he) (hz.ext he) D (fun j => j.2) (fun _ => rfl)
  let out := fun a => lastRead (x a) (z a) d D (s a).table (p := p a) (h := h a)
  have hs := Drives.replies (q := r) (A := fun a => Wires (p a) (h a))
    (t := out) (g := effort p h) hr hh
  apply ((u.pass hx hy).drives.thenDo (hs.scale 2 (fun a => by
    change effort p h a + effort p h a ≤ _
    omega))).change
  intro a
  rw [follow_before,Assembly.corrections]
  apply congrArg traceOf
  funext w
  cases w
  simp only [correctionTape,readsTape,inspectTape,out,r,Sensor.tape,lastRead,List.append_assoc]

theorem round (u : RoundArgs s p h d) (hx : RowArgs s x) (hy : RowArgs s y)
    (hz : RowArgs s z) (w D : ℕ) :
    Drives s (fun a => roundTraces (x a) (y a) (z a) (p a) (h a) w d D (s a).table)
      (effort p h) := by
  have hm := Drives.make hx u.word u.batch w u.room u.three u.capacity
  exact (hm.scale 4 (fun a => by dsimp [effort]; rw [mul_assoc]; omega)).thenDo
    (u.corrections hx hy hz D)

end RoundArgs
end LinearQFT.Control
