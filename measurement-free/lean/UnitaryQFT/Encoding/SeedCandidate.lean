import UnitaryQFT.Synthesis.LinearReadout
import UnitaryQFT.Encoding.RowBitsCore

/-! A candidate for the binary syndrome. Compute the decoder once,
retain its data bits and XOR their re-encoding with the syndrome. -/
noncomputable section
namespace UnitaryQFT.Seed
open LinearQFT LinearQFT.Circuit Finset Matrix
open Encoding hiding Bits

variable {k g : ℕ} {R : Type} [Fintype R] [DecidableEq R]

theorem encode_computes (A : Matrix R (Fin k) ℤ) (h : Batch.Network A g) :
    Computes (encode A) (g*185) := by
  convert compute_binaryOutput h using 1
  funext x i
  have he : Batch.plane 0 (activeSet x) = digits x := by
    funext j
    simp [Batch.plane,activeSet,digits]
  simp [encode,oddBit,binaryOutput,Sparse.bitSet,he]

theorem candidate_computes (A : Matrix R (Fin k) ℤ) (D : (R → Bool) → Bits k)
    (h : Batch.Both A (336*k)) (hr : Fintype.card R ≤ 4*k) (hd : Computes D (g*k)) :
    Computes (fun s : R → Bool => Sum.elim (D s) (fun i => encode A (D s) i ^^ s i))
      ((g+100000)*k) := by
  let T := Bits k × (R → Bool)
  let Y := Bits k × (R → Bool) × (R → Bool)
  have hc := hd.pair (Computes.proj (Projection.self _))
  have he := (encode_computes A h.1).pre (Projection.fst (B:=R → Bool))
  have hf := (Computes.proj (Projection.fst (B:=R → Bool) (A:=Bits k))).pair
    (he.pair (Computes.proj Projection.snd))
  have hx : Computes (fun z : Y => fun i => z.2.1 i ^^ z.2.2 i) (Fintype.card R * 5) := by
    apply Computes.assemble
    intro i
    have hl : Projection (fun z : Y => z.2.1 i) :=
      fun j => .inr ⟨Sum.inr (Sum.inl (i,j)),fun _ => rfl⟩
    have hr : Projection (fun z : Y => z.2.2 i) :=
      fun j => .inr ⟨Sum.inr (Sum.inr (i,j)),fun _ => rfl⟩
    exact Sparse.bit_xor (Computes.proj hl) (Computes.proj hr)
  have hw : Projection (fun z : T => Sum.elim z.1 z.2) := by
    rintro ⟨i|j,u⟩
    · exact .inr ⟨Sum.inl (i,u),fun _ => rfl⟩
    · exact .inr ⟨Sum.inr (j,u),fun _ => rfl⟩
  have hy := ((Computes.proj Projection.fst).pair hx).map hw
  exact ((hc.seq hf).seq hy).mono (by rw [add_mul];omega)

end UnitaryQFT.Seed
