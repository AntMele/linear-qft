import UnitaryQFT.Encoding.ReadoutState

/-! One decoder step uses the encoder twice, first on the zero plane
and then on the decoded plane with the same incoming carries. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding
variable {q k a b c : ℕ} {I S : Type} [Fintype I] [DecidableEq I] [Reg S]
  {step : Advance S I k} {D : (I → Bool) → LinearQFT.Bits k}

theorem offset_cost (hs : Computes step a) :
    Computes (fun z : Memory S I × (I → Bool) => offsetInput step z.1 z.2)
      (a+Fintype.card I*15) := by
  let X := Memory S I × (I → Bool)
  have hc : Computes (fun z : X => (z,(step (z.1.1,fun _ => false)).2)) a := by
    have h₀ : Projection (fun z : X => (z.1.1,fun _ : Fin k => false)) :=
      projPair (Projection.fst.comp Projection.fst) (Projection.const _)
    simpa only [zero_add] using
      (Computes.proj (Projection.self X)).pair ((hs.pre h₀).map Projection.snd)
  let Y := X × (I → Bool)
  let out := fun (z : Y) (i : I) => z.1.2 i ^^ z.1.1.2.1 i ^^ z.2 i ^^ z.1.1.2.2 i
  have ho : Computes out (Fintype.card I*15) := by
    apply Computes.assemble
    intro i
    have hy : Projection (fun z : Y => z.1.2 i) :=
      fun p => .inr ⟨Sum.inl (.inr (i,p)),fun _ => rfl⟩
    have hu : Projection (fun z : Y => z.1.1.2.1 i) :=
      fun p => .inr ⟨Sum.inl (.inl (.inr (.inl (i,p)))),fun _ => rfl⟩
    have hv : Projection (fun z : Y => z.1.1.2.2 i) :=
      fun p => .inr ⟨Sum.inl (.inl (.inr (.inr (i,p)))),fun _ => rfl⟩
    have hw : Projection (fun z : Y => z.2 i) :=
      fun p => .inr ⟨Sum.inr (i,p),fun _ => rfl⟩
    exact Sparse.bit_xor (Sparse.bit_xor (Sparse.bit_xor (.proj hy) (.proj hu))
      (.proj hw)) (.proj hv)
  exact hc.seq ho

theorem after_cost (hs : Computes step a) :
    Computes (fun z : (Memory S I × (I → Bool)) × LinearQFT.Bits k =>
      afterBit step z.1.1 z.1.2 z.2)
      (a+(Fintype.card I*76+Fintype.card I*10)) := by
  let X := (Memory S I × (I → Bool)) × LinearQFT.Bits k
  have hx : Projection (fun z : X => (z.1.1.1,z.2)) :=
    projPair (Projection.fst.comp (Projection.fst.comp Projection.fst)) Projection.snd
  have hp : Projection (fun z : X => (z.1.2,z.1.1.2.1)) :=
    projPair (Projection.snd.comp Projection.fst)
      (Projection.fst.comp (Projection.snd.comp (Projection.fst.comp Projection.fst)))
  have hc := (hs.pre hx).pair (Computes.proj hp)
  let Y := (S × (I → Bool)) × (I → Bool) × (I → Bool)
  let error := fun (z : Y) (i : I) => z.2.1 i ^^ z.1.2 i ^^ z.2.2 i
  let next := fun (z : Y) (i : I) => carryBit (z.1.2 i) (error z i) (z.2.2 i)
  have hu (i : I) : Projection (fun z : Y => z.1.2 i) :=
    fun p => .inr ⟨Sum.inl (.inr (i,p)),fun _ => rfl⟩
  have hy (i : I) : Projection (fun z : Y => z.2.1 i) :=
    fun p => .inr ⟨Sum.inr (.inl (i,p)),fun _ => rfl⟩
  have hv (i : I) : Projection (fun z : Y => z.2.2 i) :=
    fun p => .inr ⟨Sum.inr (.inr (i,p)),fun _ => rfl⟩
  have he (i : I) : Computes (fun z => error z i) 10 :=
    Sparse.bit_xor (Sparse.bit_xor (.proj (hy i)) (.proj (hu i))) (.proj (hv i))
  have hn : Computes next (Fintype.card I*76) := by
    apply Computes.assemble
    intro i
    exact Sparse.bit_xor (.proj (hu i))
      ((Sparse.bit_xor (he i) (.proj (hu i))).conjunction
        (Sparse.bit_xor (.proj (hv i)) (.proj (hu i))))
  have ho : Computes (fun z : Y => (z.1.1,next z,error z))
      (Fintype.card I*76+Fintype.card I*10) := by
    simpa only [zero_add] using (Computes.proj (Projection.fst.comp Projection.fst)).pair
      (hn.pair (Computes.assemble (f:=error) he))
  exact hc.seq ho

theorem read_cost (hs : Computes step a) (hd : Computes D b) :
    Computes (readBit step D) (b+2*a+101*Fintype.card I) := by
  let X := Memory S I × (I → Bool)
  have hc := (Computes.proj (Projection.self X)).pair ((offset_cost hs).seq hd)
  have hm := (after_cost hs).pair (Computes.proj Projection.snd)
  exact (hc.seq hm).mono (by omega)

end UnitaryQFT.Readout
