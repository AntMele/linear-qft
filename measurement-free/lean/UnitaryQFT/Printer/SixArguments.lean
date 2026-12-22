import UnitaryQFT.Printer.RowSelector

/-! The three products use six input arrays. The printer combines the encoder, its transpose and the two masks to obtain their wire lists. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Calibration Encoder
variable {S T U : Frame} {r : T → S} {k n q d w m p s j a b g h : S → ℕ}
    {C : ℕ} {R : Encoder.Reader}
open UnitaryQFT.Encoding Batch
variable {I J K : S → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Key (I i)] [∀ i, Key (J i)] [∀ i, Key (K i)]
    {u : ∀ i, Index (I i)} {v : ∀ i, Index (J i)} {z : ∀ i, Index (K i)}
    {c : ∀ i, Net (I i) (J i)} {t : ∀ i, Net (J i) (K i)}
    {x : ∀ i, Net (I i) (K i)} {dir : Option Bool}
open Arguments
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {φ : ∀ i, Plan (A i) (V (I i) (s i))} {ψ : ∀ i, Plan (A i) (V (I i) (s i))}
variable {O : S → Type} [∀ i, Fintype (O i)] [∀ i, DecidableEq (O i)]
    [∀ i, Key (O i)] {o : ∀ i, Index (O i)}
    {L : ∀ i, Net (I i ⊕ I i) (J i)} {M N : ∀ i, Net (J i) (O i)}
    {w₁ : ∀ i, Plan (A i) (V (J i) (s i))} {w₂ : ∀ i, Plan (A i) (V (K i) (s i))}
    {w₃ : ∀ i, Read (A i) (O i → Bool)} {l : S → ℕ} {y : ∀ i, Circuit (Shift (s i))}

set_option maxHeartbeats 1500000 in
theorem Plans.evaluate (e : Indexing S u) (f : Indexing S v) (w : Indexing S o)
    (j : Indexing S z) (fs : FastNat S s) (hg : Flows S none s a L)
    (hc : Flows S none s b M) (ht : Flows S none s d N) (he : Flows S none s n t)
    (hx : Plans S (fun i => 6*((u i).count*s i)) φ)
    (hy : Plans S (fun i => 6*((u i).count*s i)) ψ)
    (hr : Plans S (fun i => 6*((v i).count*s i)) w₁)
    (hw : Map S w₃) (hz : Plans S (fun i => 6*((z i).count*s i)) w₂) :
    Plans S (fun i => 3000*((u i).count+(v i).count+(o i).count+(z i).count+
      a i+b i+d i+n i)*(s i+1))
      (fun i => Arguments.evaluate (u i) (v i) (o i) (z i) (s i) (L i) (M i) (N i)
        (t i) (φ i) (ψ i) (w₁ i) (w₃ i) (w₂ i)) := by
  have P := hx.sumPlan (hr.component hg e f fs (Map.inl S I I)) e fs
  have Q := hy.sumPlan (hr.component hg e f fs (Map.inr S I I)) e fs
  have H := (Q.combined hx hg e fs).sumPlan (hr.skew hw hc ht f w fs) f fs
  have R := H.sumPlan (hz.chain (he.back (by decide)) (j.bits fs) (j.count.mul fs)) f fs
  have U := hr.negPlan f fs
  have V := (U.chain (he.go (by decide)) (f.bits fs) (f.count.mul fs)).negPlan j fs
  apply (((P.pair Q).pair (U.pair R)).pair (hz.pair V)).mono
  intro i
  unfold Net.fee
  ring_nf
  omega

theorem Plans.inputs (e : Indexing S u) (f : Indexing S v) (w : Indexing S o)
    (j : Indexing S z) (fs : FastNat S s) (fl : FastNat S l)
    (hg : Flows S none s a L) (hc : Flows S none s b M)
    (ht : Flows S none s d N) (he : Flows S none s n t) :
    Plans S (fun i => 3000*((u i).count+(v i).count+(o i).count+(z i).count+
      a i+b i+d i+n i)*(s i+1))
      (fun i => Arguments.inputs (u i) (v i) (o i) (z i) (s i) (l i)
        (L i) (M i) (N i) (t i)) := by
  unfold Arguments.inputs
  apply Plans.evaluate e f w j fs hg hc ht he
  · apply Plans.fromRead (e.bits fs) (e.count.mul fs)
    exact ⟨fun _ _ h => ((((h.inl _).inl _).inl _).inl _).inr _⟩
  · apply Plans.fromRead (e.bits fs) (e.count.mul fs)
    exact ⟨fun _ _ h => ((((h.inr _).inl _).inl _).inl _).inr _⟩
  · apply Plans.fromRead (f.bits fs) (f.count.mul fs)
    exact ⟨fun _ _ h => (((h.inr _).inl _).inl _).inr _⟩
  · exact ⟨fun _ _ h => ((h.inr _).inl _).inr _⟩
  · apply Plans.fromRead (j.bits fs) (j.count.mul fs)
    constructor
    intro T r h k hk
    apply ((Map.padRows K fl fs).on h hk).either
    · intro U q l x hx he
      simp only [he,Sum.elim_inl]
      exact hx.inl _
    · intro U q l x hx he
      simp only [he,Sum.elim_inr]
      exact (hx.inr _).inr _

end UnitaryQFT.Preprocessing.Wired.Printer
