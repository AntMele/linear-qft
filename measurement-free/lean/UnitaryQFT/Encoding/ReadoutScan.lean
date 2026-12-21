import UnitaryQFT.Encoding.ReadoutBit

/-! Appendix I. A full scan invokes the binary decoder once per bit
plane. Its reversible implementation never recomputes lower planes.
The bound counts both gates and scratch qubits on every input. -/
noncomputable section
namespace UnitaryQFT.Readout
open LinearQFT LinearQFT.Circuit Finset Subword Encoding Seed
variable {q k a b c : ℕ} {I S : Type} [Fintype I] [DecidableEq I] [Reg S]
  {step : Advance S I k} {D : (I → Bool) → LinearQFT.Bits k}
  {R : I → Row k} {s : (Fin k → Word q) → ℕ → S}

def prefixWords (t : Fin k → Word q) (n : ℕ) (i : Fin k) :=
  (bitsEquiv q).symm fun j => if j.val < n then bit (t i) j else false

theorem prefix_bit (t : Fin k → Word q) (n : ℕ) (i : Fin k) (j : Fin q) :
    bit (prefixWords t n i) j = if j.val < n then bit (t i) j else false := by
  rw [← bitsEquiv_apply,prefixWords,Equiv.apply_symm_apply]

theorem prefix_start (t : Fin k → Word q) : prefixWords t 0 = fun _ => 0 := by
  funext i
  apply bit_ext
  intro j
  change bit _ j.val = bit _ j.val
  simp [prefix_bit]

theorem prefix_end (t : Fin k → Word q) : prefixWords t q = t := by
  funext i
  apply bit_ext
  intro j
  change Fin q at j
  change bit _ j.val = bit _ j.val
  simp [prefix_bit,j.isLt]

theorem prefix_next (t : Fin k → Word q) (j : Fin q) :
    update (prefixWords t j.val) j (message t j) = prefixWords t (j.val+1) := by
  funext i
  apply bit_ext
  intro l
  change Fin q at l
  change bit _ l.val = bit _ l.val
  rw [update_bit,prefix_bit,prefix_bit]
  by_cases h : l = j
  · subst l; simp [message]
  · have he : l.val < j.val+1 ↔ l.val < j.val := by
      have := mt Fin.ext h
      omega
    simp only [if_neg h,he]

def progressAt (s : (Fin k → Word q) → ℕ → S) (R : I → Row k)
    (D : (I → Bool) → LinearQFT.Bits k) (n : ℕ) (y : I → Word q) :=
  let t := scan R D y q
  (register s R t (errors R y t) n,prefixWords t n)

theorem write_plane (j : Fin q) :
    Projection (fun z : (Memory S I × LinearQFT.Bits k) × (Fin k → Word q) =>
      (z.1.1,update z.2 j z.1.2)) := by
  rintro (p|⟨i,l⟩)
  · exact .inr ⟨Sum.inl (.inl p),fun _ => rfl⟩
  · change Fin q at l
    by_cases h : l = j
    · exact .inr ⟨Sum.inl (.inr (i,())),fun _ => by simp [update_bit,h]⟩
    · exact .inr ⟨Sum.inr (i,l),fun _ => by simp [update_bit,h]⟩

theorem progress_cost (hs : Valid s step R) (hc : Computes (readBit step D) a)
    (n : ℕ) (hn : n ≤ q) : Computes (progressAt s R D n) (n*a) := by
  induction n with
  | zero =>
    let init : Memory S I := (s (fun _ => 0) 0,fun _ => false,fun _ => false)
    have h : progressAt s R D 0 = fun _ => (init,fun _ => 0) := by
      funext y
      simp only [progressAt,prefix_start,register,incoming_zero,previous,init]
      rw [hs.start _ (fun _ => 0)]
    rw [h,zero_mul]
    exact .proj (Projection.const _)
  | succ n ih =>
    let j : Fin q := ⟨n,hn⟩
    have hp : Projection (fun y : I → Word q => col y j) :=
      fun p => .inr ⟨(p.1,j),fun _ => rfl⟩
    let X := (Memory S I × (Fin k → Word q)) × (I → Bool)
    have pull : Projection (fun z : X => (z.1.1,z.2)) :=
      projPair (Projection.fst.comp Projection.fst) Projection.snd
    have hold : Projection (fun z : X => z.1.2) := Projection.snd.comp Projection.fst
    have hread := ((hc.pre pull).pair (Computes.proj hold)).map (write_plane j)
    have h := ((ih (by omega)).pair (.proj hp)).seq hread
    rw [Nat.succ_mul]
    convert h using 1
    funext y
    have he := hs.read D y j
    dsimp only [progressAt] at he ⊢
    rw [he]
    exact Prod.ext rfl (prefix_next _ j).symm

theorem scan_cost_tight {G : Matrix I (Fin k) ℤ} (h : Batch.Network G c)
    (hr : Represents G R q) (hd : Computes D b) :
    Computes (decode (q:=q) R D) (q*(b+152*c+101*Fintype.card I)) := by
  obtain ⟨S,hs,start,s,step,hc,hi,he⟩ := stream_network h q
  have hv : Valid s step R := by
    refine ⟨fun t u => (hi t).trans (hi u).symm,?_⟩
    intro t j
    exact (he t j).trans (Prod.ext rfl (funext fun i => congrArg (fun z : Word q => bit z j) (hr t i)))
  have hp := (progress_cost hv (read_cost hc hd) q le_rfl).map Projection.snd
  simpa only [progressAt,prefix_end,decode,← Nat.mul_assoc] using hp

theorem scan_cost {G : Matrix I (Fin k) ℤ} (h : Batch.Network G c)
    (hr : Represents G R q) (hd : Computes D b) :
    Computes (decode (q:=q) R D) (q*(b+2000*(c+Fintype.card I))) :=
  (scan_cost_tight h hr hd).mono (Nat.mul_le_mul_left q (by omega))

end UnitaryQFT.Readout
