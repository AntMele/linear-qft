import LinearQFT.External.BitMachine
import LinearQFT.Tables.Time

/-!
Appendix C uses a strongly explicit lossless graph family. This file
specifies the interface for that construction. LinearQFT.Expanders
proves the graph properties and LinearQFT.BitCode implements both
programs. See docs/ProofMap.md for the relation to the cited construction.

The two finite machines give dimensions and single neighbors of the
UNPADDED graph. They have no access to the message, the syndrome, a
decoder, the target precision, or the quantum circuit.
-/

namespace LinearQFT.Decoder
open BitMachine DecodeRAM

def polyCost (C e h : ℕ) := C * bits (h+2)^e

theorem polyCost_mono {h k : ℕ} (C e : ℕ) (hle : h ≤ k) :
    polyCost C e h ≤ polyCost C e k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (bits_mono (Nat.add_le_add_right hle _)) e)

structure Explicit (A : Family) where
  dimensions : Machine
  neighbor : Machine
  C : ℕ
  degree : ℕ
  dims : ∀ i, dimensions.Returns (arguments i 0 0 0) (A.size i) (A.checks i)
    (polyCost C degree (A.size i))
  column : ∀ i (v : Fin (A.size i)) (k : Fin ((A.G i).col v).card),
    neighbor.Returns (arguments i (A.size i) v k) ((((A.G i).col v).orderEmbOfFin rfl k).val)
      0 (polyCost C degree (A.size i))

namespace Explicit
variable {A : Family} (E : Explicit A)

def dimensionQuery (i H : ℕ) :=
  E.dimensions.readResult (arguments i 0 0 0) (polyCost E.C E.degree H)

def entry (i h v k : ℕ) :=
  (E.neighbor.readResult (arguments i h v k) (polyCost E.C E.degree h)).1

/-- Only h rows of d entries are queried. -/
def sourceMem (i h t : ℕ) : Mem
  | .source => fun v k => if v < h ∧ k < A.d then E.entry i h v k else 0
  | .sourceRows => fun _ _ => t
  | _ => fun _ _ => 0

theorem dimensions_correct {i H : ℕ} (hi : A.size i ≤ H) :
    E.dimensionQuery i H = (A.size i,A.checks i) :=
  E.dimensions.result (E.dims i) (polyCost_mono _ _ hi)

theorem source_correct (i : ℕ) :
    Source (A.G i) (E.sourceMem i (A.size i) (A.checks i)) := by
  refine ⟨?_,rfl⟩
  intro v k
  have hk := k.isLt.trans_le (A.regular i v).le
  have he := E.neighbor.result (E.column i v k) le_rfl
  simp only [sourceMem, v.isLt, hk, and_self, if_pos, entry,he]

/-- Search each index at most once and stop at the first adequate size.
The fuel can be set to t using strict growth alone. -/
def scanIndex (t H : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k+1, i => if t ≤ 4*(E.dimensionQuery i H).1 then i else scanIndex t H k (i+1)

def upper (A : Family) (t : ℕ) := A.batch 0 + A.ratio * t

def find (t : ℕ) := E.scanIndex t (upper A t) t 0

theorem scanIndex_correct (t : ℕ) {k i : ℕ} (hlo : i ≤ A.pick t) (hhi : A.pick t ≤ i + k) :
    E.scanIndex t (upper A t) k i = A.pick t := by
  induction k generalizing i with
  | zero => rw [scanIndex]; omega
  | succ k ih =>
    have hmono : StrictMono A.size := strictMono_nat_of_lt_succ A.growing
    have hu : A.size i ≤ upper A t := by
      have hh := A.pick_upper t
      unfold Family.batch at hh
      unfold upper Family.batch
      have := hmono.monotone hlo
      omega
    rw [scanIndex, E.dimensions_correct hu]
    split
    · next hz =>
      exact le_antisymm hlo (Nat.find_min' (A.unbounded t) hz)
    · next hz =>
      have hn : i ≠ A.pick t := fun he => hz (by rw [he]; exact A.pick_lower _)
      exact ih (by omega) (by omega)

theorem find_correct (t : ℕ) : E.find t = A.pick t := by
  apply E.scanIndex_correct _ (Nat.zero_le _)
  have he : t ≤ A.batch t := by
    have := A.size_gt t
    unfold Family.batch; omega
  simpa [Family.pick] using Nat.find_min' (A.unbounded t) he

def tables (t : ℕ) : Mem :=
  let i := E.find t
  let dims := E.dimensionQuery i (upper A t)
  build.exec (shape (4*dims.1) dims.1 1 A.d A.D) (fun _ => 0)
    (E.sourceMem i dims.1 dims.2)

theorem tables_correct (t : ℕ) :
    Tables (A.code (A.pick t)).graph (E.tables t) := by
  have hh := A.pick_upper t
  have hu : A.size (A.pick t) ≤ upper A t := by
    unfold upper
    unfold Family.batch at *
    omega
  rw [tables,E.find_correct,E.dimensions_correct hu]
  exact build_spec (E.source_correct _) (A.regular _) (A.bounded _) (A.room _) _

end Explicit
end LinearQFT.Decoder
