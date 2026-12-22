import UnitaryQFT.Printer.Network

/-! Splitting a network concatenates its two outputs. In the reverse direction we split the input and add the two contributions. -/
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

theorem Plans.part {w : ∀ i, J i → I i} (fs : FastNat S s)
    (e : Indexing S v) (a : Map S w) :
    Plans S (fun i => 6*((v i).count*s i)) (fun i => Net.part (s i) (v i) (w i)) := by
  unfold Net.part
  apply Plans.fromRead (e.bits fs) (e.count.mul fs)
  exact ⟨fun h _ j => ((a.on h j.fst).pair j.snd).inr _⟩

theorem Plans.glue (fs : FastNat S s) (a : Indexing S v) (b : Indexing S z) :
    Plans S (fun i => 6*(((v i).count+(z i).count)*s i))
      (fun i => Net.glue (s i) (v i) (z i)) := by
  unfold Net.glue
  apply Plans.fromRead ((a.sum b).bits fs) ((a.count.add b.count).mul fs)
  constructor
  intro T r l j hj
  apply hj.fst.either
  · intro U q d k hk he
    simp only [he,Sum.elim_inl]
    exact ((hk.pair (hj.snd.pull d)).inl _).inr _
  · intro U q d k hk he
    simp only [he,Sum.elim_inr]
    exact ((hk.pair (hj.snd.pull d)).inr _).inr _

theorem Flows.split (a : Flows S dir s g c) (b : Flows S dir s h x)
    (e : Indexing S u) (f : Indexing S v) (l : Indexing S z) (fs : FastNat S s) :
    Flows S dir s (fun i => g i+h i+3*(u i).count+(v i).count+(z i).count)
      (fun i => (c i).split (u i) (v i) (z i) (x i)) := by
  constructor
  · intro j
    apply (((a.go j).pair (b.go j)).chain (Plans.glue fs f l)
      ((f.bits fs).join (l.bits fs) (f.count.mul fs))
      ((f.count.mul fs).add (l.count.mul fs))).mono
    intro i
    unfold Net.fee
    ring_nf
    omega
  · intro j
    apply ((((Plans.part fs f (Map.inl S J K)).chain (a.back j) (f.bits fs) (f.count.mul fs)).pair
      ((Plans.part fs l (Map.inr S J K)).chain (b.back j) (l.bits fs) (l.count.mul fs))).chain
        (Plans.arrayPlus fs e) ((e.bits fs).join (e.bits fs) (e.count.mul fs))
        ((e.count.mul fs).add (e.count.mul fs))).mono
    intro i
    unfold Net.fee
    ring_nf
    omega

end UnitaryQFT.Preprocessing.Wired.Printer
