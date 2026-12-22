import UnitaryQFT.Printer.RowPlans

/-! A row selector reuses the plan for the unmasked rows. The antisymmetric term uses the same two networks with their roles interchanged. -/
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

theorem Plans.selectRows {l : ∀ i, Read (A i) (I i → Bool)} (x : Plans S g φ)
    (w : Map S l) (e : Indexing S u) (fs : FastNat S s) :
    Plans S (fun i => g i+44*(u i).count*(s i+1))
      (fun i => Arguments.selectRows (u i) (s i) (l i) (φ i)) := by
  apply (((Plans.fromRead e.switches e.count w).pair x).chain
    (Plans.retain fs e) (e.switches.join (e.bits fs) e.count) (e.count.add (e.count.mul fs))).mono
  intro i
  ring_nf
  omega

variable {l : ∀ i, Read (A i) (J i → Bool)} {y : ∀ i, Net (I i) (J i)}

theorem Plans.mixRows (x : Plans S g φ) (w : Map S l)
    (a : Flows S none s b c) (d : Flows S none s h y)
    (e : Indexing S u) (f : Indexing S v) (fs : FastNat S s) :
    Plans S (fun i => g i+((u i).count+133*(b i+h i)+45*(v i).count)*(s i+1))
      (fun i => Arguments.mixRows (u i) (v i) (s i) (c i) (y i) (l i) (φ i)) := by
  apply (((x.chain (a.go (by decide)) (e.bits fs) (e.count.mul fs)).selectRows w f fs).chain
    (d.back (by decide)) (f.bits fs) (f.count.mul fs)).mono
  intro i
  unfold Net.fee
  ring_nf
  omega

theorem Plans.skew (x : Plans S g φ) (w : Map S l)
    (a : Flows S none s b c) (d : Flows S none s h y)
    (e : Indexing S u) (f : Indexing S v) (fs : FastNat S s) :
    Plans S (fun i => 2*g i+(266*(b i+h i)+872*(u i).count+90*(v i).count)*(s i+1))
      (fun i => antisymmetric (u i) (v i) (s i) (c i) (y i) (l i) (φ i)) := by
  apply ((x.mixRows w a d e f fs).sumPlan ((x.mixRows w d a e f fs).negPlan e fs) e fs).mono
  intro i
  ring_nf
  omega

theorem Map.padWire (fk : FastNat S k) (fs : FastNat S s) :
    Map S (fun i => Arguments.padWire (k i) (s i)) := by
  constructor
  intro T r l j hj
  have B := (fs.sub fk).pull l
  apply Fast.branch (P:=fun i => s (r i)-k (r i) ≤ (j i).val) (B.le hj.val)
  · intro U q z h
    have H (i : U) : (j (q i)).val-(s (r (q i))-k (r (q i))) < k (r (q i)) := by
      have := (j (q i)).isLt
      have := h i
      omega
    simp only [Arguments.padWire,if_pos (h _),dif_pos (H _)]
    apply Fast.inr
    exact Fast.byValue ((hj.val.sub B).pull z)
  · intro U q z h
    simp only [Arguments.padWire,if_neg (h _)]
    exact (Fast.fixed U false).inl _

theorem Map.padRows (I : S → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Key (I i)] (fk : FastNat S k) (fs : FastNat S s) :
    Map S (fun i => Arguments.padRows (I:=I i) (k i) (s i)) := by
  constructor
  intro T r l j hj
  unfold Arguments.padRows
  apply ((Map.padWire fk fs).on l hj.snd).either
  · intro U q z u hu he
    simp only [he,Sum.elim_inl]
    exact hu.inl _
  · intro U q z u hu he
    simp only [he,Sum.elim_inr]
    exact ((hj.fst.pull z).pair hu).inr _

end UnitaryQFT.Preprocessing.Wired.Printer
