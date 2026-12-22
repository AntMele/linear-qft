import HexagonV2.Lookup.CountCost
import HexagonV2.Lookup.Selector

/-!
# Testing one offset on each copy

Block indices are appended to the table before replication. The
sorts see the indices and ranks, and the selectors see the copied
table bits. Their common input specifies one offset and proposed
answer for each live copy.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open UnitaryQFT.Preprocessing.Wired

abbrev Probe (d : ℕ) := Word d × Bool
abbrev Jobs (q d n : ℕ) := Requests q (Probe d) n
abbrev Segments (q d : ℕ) := Fin (2^q) → Word (2^d)
abbrev Headers (q d : ℕ) := Word q × Word (2^d)
abbrev Copies (q d n : ℕ) := Replicate.Data n (q+1) (Headers q d)
abbrev Choices (n d : ℕ) := Fin n → Probe d

def indexBlocks (y : Segments q d) : Fin (2^q) → Headers q d := fun i => (label i,y i)

def Make (z : Tags q (q+1) n) (y : Segments q d) : Copies q d n :=
  Transport.ranked z (indexBlocks y)

def QueriesOK (x : Jobs q d n) (y : Segments q d) : Prop :=
  ∀ i, (x i).1 = true → bit (y (address (x i).2.1)) (x i).2.2.1.val = (x i).2.2.2

def fillRows (z : Copies q d n × Choices n d) : Tagged q (q+1) (Probe d) n :=
  trim fun i => (z.1.1 i,(z.1.2 i).2.1,(z.1.2 i).1,z.2 i)

def choicePins (z : Copies q d n) : Choices n d := fun i => pin (z.1 i) (Probe d)

def bitTest (z : Bool × Probe d × Word (2^d)) : Bool :=
  !z.1 || decide (readDigit (z.2.1.1,z.2.2) = z.2.1.2)

def testRows (z : Copies q d n × Choices n d) : Bool :=
  decide ((fun i => bitTest (z.1.1 i,z.2 i,(z.1.2 i).2.2)) = (fun _ => true))

theorem fillRows_make (z : Tags q (q+1) n) (y : Segments q d) (a : Choices n d) :
    fillRows (Make z y,a) = assigned z a := by
  funext i
  cases h : z i <;>
    simp [fillRows,trim,Make,Transport.ranked,Transport.rows,assigned,ticket,indexBlocks,keep,h]

theorem choicePins_make (z : Tags q (q+1) n) (y : Segments q d) :
    choicePins (Make z y) = coinsFor z (Probe d) := rfl

theorem testRows_make (z : Tags q (q+1) n) (y : Segments q d) (a : Choices n d) :
    testRows (Make z y,a) = true ↔ QueriesOK (strip ∘ assigned z a) y := by
  rw [testRows,decide_eq_true_eq,funext_iff]
  apply forall_congr'
  intro i
  cases h : z i <;>
    simp [Make,Transport.ranked,Transport.rows,assigned,ticket,indexBlocks,strip,h,bitTest,readDigit]

theorem ok_trim (x : Jobs q d n) (y : Segments q d) :
    QueriesOK (trim x) y ↔ QueriesOK x y := by
  apply forall_congr'
  intro i
  cases h : (x i).1 <;> simp [trim,keep,h]

theorem ok_simple (S : SimpleSort (Probe d) q n u c) (x : Jobs q d n) (y : Segments q d) :
    QueriesOK (S.sorted x) y ↔ QueriesOK x y :=
  (perm_all (S.perm x) (fun z =>
    z.1 = true → bit (y (address z.2.1)) z.2.2.1.val = z.2.2.2)).trans (ok_trim _ _)

theorem ok_rank (S : RankSort (Probe d) q p n u c)
    (z : Tags q p n) (a : Choices n d) (y : Segments q d) :
    QueriesOK (strip ∘ S.sorted (assigned z a)) y ↔ QueriesOK (strip ∘ assigned z a) y := by
  have hh := S.perm (assigned z a)
  rw [trim_fixed _ (assigned_clean _ _)] at hh
  exact perm_all hh (fun z =>
    z.1 = true → bit (y (address z.2.1)) z.2.2.2.1.val = z.2.2.2.2)

end HexagonV2.Lookup
