import UnitaryQFT.Printer.CheckLayout

/-! The validity test compares the term index, counts the indicated bits and checks two inclusions. Only the six field addresses and their lengths are needed to print it. -/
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
open Encoding.Sparse
variable {w : S → ℕ} {l : S → ℕ} {A : S → Type} [∀ i, Reg (A i)]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Key (Pos (A i))]

theorem Codes.fields (e : Indexing S u) (f : Indexing S v) (q : Indexing S z)
    (fa : FastNat S a) (fs : FastNat S s) (ft : FastNat S w) (fd : FastNat S d)
    {W : ∀ i, A i → Word (a i)} {L : ∀ i, A i → I i → Bool}
    {P H : ∀ i, A i → J i → Bool} {U V : ∀ i, A i → K i → Bool}
    {rw : ∀ i, Read (A i) (Word (a i))} {rl : ∀ i, Read (A i) (I i → Bool)}
    {rp rh : ∀ i, Read (A i) (J i → Bool)} {ru rv : ∀ i, Read (A i) (K i → Bool)}
    (aw : Map S rw) (al : Map S rl) (ap : Map S rp) (ah : Map S rh)
    (au : Map S ru) (av : Map S rv)
    (hw : ∀ i, Reads (rw i) (W i)) (hl : ∀ i, Reads (rl i) (L i))
    (hp : ∀ i, Reads (rp i) (P i)) (hh : ∀ i, Reads (rh i) (H i))
    (hu : ∀ i, Reads (ru i) (U i)) (hv : ∀ i, Reads (rv i) (V i))
    (hj : ∀ i, (u i).count < 2 ^ d i) (hr : ∀ i, (v i).count < 2 ^ d i)
    (hq : ∀ i, (z i).count < 2 ^ d i) :
    Codes S (fun i => Code.fields (u i) (v i) (z i) (s i) (w i) (d i)
      (hw i) (hl i) (hp i) (hh i) (hu i) (hv i) (hj i) (hr i) (hq i)) := by
  unfold Code.fields
  apply Codes.weaken
  apply meet _ (subset q av au hv hu)
  apply meet _ (small q fd ft au hu hq)
  apply meet _ (small f fd ft ap hp hr)
  apply meet _ (subset f ap ah hp hh)
  apply meet _ (small e fd ft al hl hj)
  apply meet _ (small e fd (.const S 0) al hl hj).inv
  apply Codes.same
  exact (ltConst fa fs).pre aw (orderWord _) fa hw

end UnitaryQFT.Preprocessing.Wired.Printer
