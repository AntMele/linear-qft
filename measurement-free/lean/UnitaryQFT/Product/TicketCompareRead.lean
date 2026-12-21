import UnitaryQFT.Product.TicketCompareBits

/-! Batch retrieval from the one table for π/4. The addresses have
six extra bits. Four interleaved words of length 64s cover the entire
address range even when 2s is not a power of two. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Ticket
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort
open scoped Real
variable {n h L D b : ℕ}

private def slice (f : ℕ → Bool) (t : Fin 4) (L : ℕ) :=
  (bitsEquiv L).symm fun i => f (i.val * 4 + t.val)

private theorem slice_val (f : ℕ → Bool) (t : Fin 4) (i : ℕ) (hi : i < L) :
    bit (slice f t L) i = f (i*4+t.val) :=
  congrFun ((bitsEquiv L).apply_symm_apply (fun j => f (j.val*4+t.val))) ⟨i,hi⟩

private def request (L D : ℕ) (z : Fin n → Word h) (i : Positions L D) : Word (logSize L) :=
  if hi : i.val < n then Lookup.high (logSize L) 2 (z ⟨i.val,hi⟩) else 0

private theorem request_proj : Projection (request (n:=n) (h:=h) L D) := by
  rintro ⟨i,p⟩
  by_cases hi : i.val < n
  · have hh := ((Lookup.high_proj h (logSize L) 2).comp (get_proj (⟨i.val,hi⟩ : Fin n))) p
    simpa only [request,hi,dif_pos,at_array] using hh
  · exact .inl ⟨false,fun z => by simp [request,hi]⟩

private theorem slice_cost (hl : 2^h ≤ 4*L) (hn : n ≤ degree L D)
    (hu : Computes (readAt (s:=L) (q:=D)) b) (f : ℕ → Bool) (t : Fin 4) :
    Computes (fun z : Fin n → Word h => fun i =>
      f ((z i).val / 4 * 4 + t.val)) b := by
  have hh := hu.pre (projPair (Projection.const (slice f t L))
    (request_proj (n:=n) (h:=h)))
  have hp : Projection (fun z : Positions L D → Bool => z ∘ Fin.castLE hn) :=
    fun p => .inr ⟨(Fin.castLE hn p.1,p.2),fun _ => rfl⟩
  convert hh.map hp using 1
  funext z i
  have hi : (z i).val / 4 < L := by
    have := ZMod.val_lt (z i)
    omega
  have ht : (z i).val / 4 < 2^logSize L :=
    hi.trans_le ((show L ≤ 2*L by omega).trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  simp only [Function.comp_apply,readAt,addressBit,request,Fin.coe_castLE,dif_pos i.isLt,
    Fin.eta,Lookup.high,ZMod.val_natCast,show (2:ℕ)^2 = 4 by decide,Nat.mod_eq_of_lt ht]
  exact (slice_val f t _ hi).symm

private def payload (z : (Fin 4 → Fin n → Bool) × (Fin n → Word h))
    (i : Fin n) : Word 4 × Word (logSize 4) :=
  ((bitsEquiv 4).symm (fun t => z.1 t i), Lookup.low 2 (z.2 i))

private theorem payload_proj (i : Fin n) :
    Projection (fun z : (Fin 4 → Fin n → Bool) × (Fin n → Word h) => payload z i) := by
  refine projPair ?_ ((Lookup.low_proj h 2).comp ((get_proj i).comp Projection.snd))
  intro t
  exact .inr ⟨Sum.inl (t,i,()),fun z =>
    congrFun ((bitsEquiv 4).apply_symm_apply (fun l => z.1 l i)) t⟩

theorem batch_cost (hl : 2^h ≤ 4*L) (hn : n ≤ degree L D)
    (hu : Computes (readAt (s:=L) (q:=D)) b) (f : ℕ → Bool) :
    Computes (fun z : Fin n → Word h => fun i => f (z i).val) (4*b + n*2464) := by
  let fetch := fun z : Fin n → Word h => fun t : Fin 4 =>
    fun i => f ((z i).val / 4 * 4 + t.val)
  have hc := Computes.assemble (f:=fetch) (slice_cost hl hn hu f)
  let Y := (Fin 4 → Fin n → Bool) × (Fin n → Word h)
  let out := fun z : Y => fun i => addressBit (payload z i)
  have hd := Computes.assemble (f:=out) (fun i =>
    (addressBit_cost (s:=4) (by decide)).pre (payload_proj i))
  rw [Fintype.card_fin] at hc hd
  convert ((hc.pair (Computes.proj (Projection.self _))).seq hd) using 1
  funext z i
  let t : Fin 4 := ⟨(z i).val % 4, Nat.mod_lt _ (by decide)⟩
  have he : (Lookup.low 2 (z i)).val = t.val := Lookup.low_val 2 (z i)
  change f (z i).val = bit ((bitsEquiv 4).symm (fun t => fetch z t i)) (Lookup.low 2 (z i)).val
  rw [he,← bitsEquiv_apply,Equiv.apply_symm_apply]
  change f (z i).val = f ((z i).val / 4 * 4 + (z i).val % 4)
  congr 1
  omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Ticket
