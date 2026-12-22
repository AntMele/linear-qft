import UnitaryQFT.Printer.PrintArrays

/-! The subword phase circuit uses the same three arrays as the evaluated arguments. Its addresses are independent of the amplitudes. -/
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

theorem Indexing.paired (e : Indexing S u) (fs : FastNat S s) :
    Order S (fun i => pairOrder (u i) (s i)) :=
  (e.bits fs).join (e.bits fs) (e.count.mul fs)

theorem Indexing.output (e : Indexing S u) (f : Indexing S v) (j : Indexing S z)
    (fs : FastNat S s) :
    Order S (fun i => Arguments.outputOrder (u i) (v i) (z i) (s i)) := by
  have E := e.count.mul fs
  have F := f.count.mul fs
  exact ((e.paired fs).join (f.paired fs) (E.add E)).join
    (j.paired fs) ((E.add E).add (F.add F))

set_option maxHeartbeats 1000000 in
theorem Generates.arguments (e : Indexing S u) (f : Indexing S v) (w : Indexing S o)
    (j : Indexing S z) (fs : FastNat S s) (fl : FastNat S l)
    (hg : Flows S none s a L) (hc : Flows S none s b M)
    (ht : Flows S none s d N) (he : Flows S none s n t) (fm : FastNat S m)
    (hy : Generates S (fun i => m i*(s i+1)) y) :
    Generates S (fun i => (27100+m i)*((u i).count+(v i).count+(o i).count+(z i).count+
      a i+b i+d i+n i)*(s i+1))
      (fun i => Arguments.phase (u i) (v i) (o i) (z i) (s i) (l i)
        (L i) (M i) (N i) (t i) (y i)) := by
  have E := e.count.mul fs
  have F := f.count.mul fs
  have G := j.count.mul fs
  apply ((Plans.inputs e f w j fs fl hg hc ht he).use
    (hy.wordLayers (fm.mul fs.succ) fs e f j) (e.output f j fs)
    (((E.add E).add (F.add F)).add (G.add G))).mono
  intro i
  ring_nf
  omega

set_option maxHeartbeats 1000000 in
theorem HasPorts.phase (q : HasPorts S R) (e : Indexing S u) (hn : ∀ i, 0 < (u i).count)
    (fs : FastNat S s) (fl : FastNat S l) (fm : FastNat S m)
    (hy : Generates S (fun i => m i*(s i+1)) y) :
    Generates S (fun i => phaseFactor R (m i)*(u i).count*(s i+1))
      (fun i => Arguments.compute R (u i) (hn i) (s i) (l i) (y i)) := by
  have B := e.count.rowIndex R
  apply (Generates.arguments e B (e.count.mask R) (Indexing.fin (B.count.output R))
    fs fl (q.first fs e hn) (q.three fs e.count hn) (FastNat.repeated R fs e.count hn)
    (q.second fs e.count hn) fm hy).mono
  intro i
  unfold phaseFactor
  rw [show (27100+m i)*84*totalCap R*(u i).count =
    (27100+m i)*(84*(totalCap R*(u i).count)) by ring]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  obtain ⟨h₁,_,h₂,h₃,h₄,h₅,h₆⟩ := dimension_bound R (hn i)
  simp only [maskOrder,tripled,Index.sum,Index.fin,Arguments.Range]
  omega

theorem HasPorts.products (q : HasPorts S R) (e : Indexing S u) (hn : ∀ i, 0 < (u i).count)
    (fs : FastNat S s) (fm : FastNat S m)
    (hy : Generates S (fun i => m i*(s i+1)) y) :
    Generates S (fun i => phaseFactor R (m i)*(u i).count*(s i+1))
      (fun i => Arguments.products R (u i) (hn i) (s i) (y i)) := by
  unfold Arguments.products
  apply (q.phase e hn fs fs fm hy).view
  simp only [clusterW,Equiv.coe_fn_mk]
  sum_addresses

end UnitaryQFT.Preprocessing.Wired.Printer
