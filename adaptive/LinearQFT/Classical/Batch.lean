import LinearQFT.Classical.Execute
import LinearQFT.Factory.Size

/-! Classical work for the correction and recycling part of the factory. -/

noncomputable section
namespace LinearQFT
open Decoder DecodeRAM Factory Resource RAM

variable {A : Family} (E : Explicit A) {h p Q t : ℕ}

def listFactor (d : ℕ) := 64 * (2+d) * (1+bits d)

/-- Includes writing the 4hp measured bits and reading 8hp output bits.
The last term charges for the two enumerations of the interaction list. -/
def batchTime (m h p d D : ℕ) (a : Mem) :=
  decoder.bitOps (shape m h p d D) +
    256 * (m*p) * bits (m*p+2) + 2 * listBits m d a

def decodeFactor (d D : ℕ) := decoderFactor d D + 256 + 2*listFactor d

theorem batch_time (C : Decoder.Code h) {a : Mem} (ht : Tables C.graph a)
    (hh : 0 < h) (hp : 0 < p) :
    batchTime (4*h) h p C.d C.D a ≤ decodeFactor C.d C.D * (4*h*p) * bits (4*h*p+2) := by
  have hm : 4*h ≤ 4*h*p := Nat.le_mul_of_pos_right _ hp
  have hl := (listing_time ht C.regular (by omega)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (bits_mono (Nat.add_le_add_right hm 2)))
  unfold batchTime
  refine (Nat.add_le_add (Nat.add_le_add_right (decoder_time hh hp) _)
    (Nat.mul_le_mul_left _ hl)).trans ?_
  unfold decodeFactor listFactor
  exact le_of_eq (by ring)

/-- Lemma IV.4 for any strongly explicit graph family, including the
cost of the recovery program. The uniform instance is in Paper.Factory. -/
theorem modular_recovery (t p : ℕ) (hp : 0 < p) :
    let i := A.pick t
    let m := A.batch i
    let h := A.size i
    let C := A.code i
    let a := E.tables t
    t ≤ m ∧ m ≤ A.batch 0 + A.ratio * t ∧
    Tables C.graph a ∧
    E.graphTime t ≤ E.factor * m * bits (m+2)^E.polyDegree ∧
    stream.bitOps (shape m h p A.d A.D) ≤ decoderFactor A.d A.D * (m*p) * bits (m*p+2) ∧
    (∀ s : Fin h → Word p, solve a A.d A.D s = C.dec s) ∧
    (∀ z : Fin m → Word p, (∀ k : Fin p, ((layer z k).card : ℝ) ≤ A.tau * m) →
      solve a A.d A.D (C.graph.sums z) = z) := by
  let C := A.code (A.pick t)
  have he := E.tables_correct t
  refine ⟨A.pick_lower _,A.pick_upper _,he,E.graph_time _,stream_time
    (Nat.zero_lt_of_lt (A.size_gt _)) hp,solve_eq C he,?_⟩
  intro z hz
  exact (solve_eq C he _).trans (C.recover hz)

def Decoder.Explicit.factoryTime (Q p t : ℕ) :=
  let i := A.pick t
  let h := A.size i
  E.graphTime t + rounds Q h * batchTime (4*h) h p A.d A.D (E.tables t)

def Decoder.Explicit.factoryCharge (Q p m : ℕ) :=
  E.factor * m * bits (m+2)^E.polyDegree +
    2 * decodeFactor A.d A.D * ((Q+m)*p) * bits (m*p+2)

theorem factory_time (Q p t : ℕ) (hp : 0 < p) :
    E.factoryTime Q p t ≤ E.factoryCharge Q p (A.batch (A.pick t)) := by
  let h := A.size (A.pick t)
  have hh : 0 < h := Nat.zero_lt_of_lt (A.size_gt _)
  have hb : rounds Q h * (4*h) ≤ 2*(Q+4*h) := (rounds_cost _ hh).trans (by omega)
  have he := batch_time (A.code (A.pick t)) (E.tables_correct t) hh hp
  refine Nat.add_le_add (E.graph_time _) ((Nat.mul_le_mul_left _ he).trans ?_)
  change rounds Q h * (decodeFactor A.d A.D * (4*h*p) * bits (4*h*p+2)) ≤
    2 * decodeFactor A.d A.D * ((Q+4*h)*p) * bits (4*h*p+2)
  calc
    _ = decodeFactor A.d A.D * (rounds Q h * (4*h)) * p * bits (4*h*p+2) := by ring
    _ ≤ decodeFactor A.d A.D * (2*(Q+4*h)) * p * bits (4*h*p+2) := by gcongr
    _ = _ := by ring

/-- In particular, the list and both corrections are correct on every
branch using the same tables, including the last partial batch. -/
theorem batch_agrees (t p : ℕ) :
    let C := A.code (A.pick t)
    let a := E.tables t
    listing (A.batch (A.pick t)) A.d a = C.graph.interactions.map pairIndex ∧
    ∀ o : Checks p (A.size (A.pick t)), compute a A.d A.D o = estimate C o := by
  have he := E.tables_correct t
  exact ⟨listing_spec he (A.code _).regular,compute_eq (A.code _) he⟩

end LinearQFT
