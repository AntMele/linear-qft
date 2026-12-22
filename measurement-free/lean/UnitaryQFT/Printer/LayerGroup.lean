import UnitaryQFT.Printer.RowAverage

/-! Printing all Fourier subwords reuses the same seed list and three thresholds. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {e : ∀ i, Pos (A i) ≃ Fin (m i)} {c x : ∀ i, Circuit (A i)} {y : ∀ i, Circuit (B i)}
  {u : S → Calibration.Cuts} {gs : ∀ i, List (Gate (s i+w i+a i))}
open Outer (count)
variable {M : Compact.Machine} {z : Inner.Setup} {G J : ℕ}
  {l : ∀ i, Calibration.Lists (side C (p i))}
  {o : ∀ i, Recenter.Output (side C (p i))}
  {v : ∀ i, Circuit (Outer.Domain C (p i))}

structure SeedAccess (S : Frame) {s : S → ℕ} (l : ∀ i, Calibration.Lists (s i)) : Prop where
  width : FastNat S (fun i => (l i).width)
  work : FastNat S (fun i => (l i).work)
  scratch : FastNat S (fun i => (l i).scratch)
  products : FastNat S (fun i => (l i).product.length)
  transforms : FastNat S (fun i => (l i).fourier.length)
  product : Lists S (fun i => (l i).product.length) (fun i => (l i).product)
  fourier : Lists S (fun i => (l i).fourier.length) (fun i => (l i).fourier)

theorem SeedAccess.pull {l : ∀ i, Calibration.Lists (s i)}
    (z : SeedAccess S l) (q : Along T S r) : SeedAccess T (fun i => l (r i)) :=
  ⟨z.width.pull q,z.work.pull q,z.scratch.pull q,z.products.pull q,z.transforms.pull q,
    z.product.pull q,z.fourier.pull q⟩

theorem Generates.group (fp : FastNat S p) (tp : Tiny S p)
    (hv : Generates S (fun i => G*2^p i) v) (q : SeedAccess S l)
    (r : CutAccess S (fun i => (o i).layer.cuts))
    (hl : ∀ i, (l i).Valid C) (hp : ∀ i, 16 ≤ p i) (hs : ∀ i, side C (p i) ≤ p i) :
    Generates S (fun i => Layer.constant C G * 2^p i)
      (fun i => Layer.group (v i) (l i) (o i)) := by
  apply (hv.transform q.fourier (fp.count tp) (fp.side C tp) q.work q.scratch
    fp.resolution q.transforms r).mono
  intro i
  have hu := Outer.word_bound (p i)
  have hb : side C (p i) ≤ Dyadic.wordWidth (p i) := (hs i).trans (by omega)
  have hc := (hl i).allocated.trans (Nat.mul_le_mul_left C hb)
  have he := (hl i).fourier_length.trans (Nat.mul_le_mul_left C hb)
  rw [←Outer.packed (hp i)]
  unfold Layer.constant Layer.expense Fourier.resolution
  have hx := Nat.mul_le_mul_left (count (p i)) hc
  have hy := Nat.mul_le_mul_left (count (p i)) he
  have hz := Nat.mul_le_mul_left (count (p i)) hb
  have hi := Nat.mul_le_mul_left (count (p i)) (show 1 ≤ Dyadic.wordWidth (p i) by omega)
  ring_nf at hx hy hz hi ⊢
  omega

end UnitaryQFT.Preprocessing.Wired.Printer
