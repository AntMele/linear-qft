import HexagonV2.Ports.Count
import HexagonV2.Products.Terms
import HexagonV2.Routed.Contract

/-!
# Reading a data bit after routing

For an occupied slot the header identifies its original group.
Routing that group's local table therefore gives precisely the
bit prescribed by the label.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}


open HexagonV2.Lookup

def tables (addr : Labels m n p) (a : Lookup.Data m v u) : Lookup.Data n v u :=
  (routed addr a.1, a.2)

variable {S : Side}

theorem reads_table (F : Bank S p q t g m D u b) (α : Correction.Data q g)
    (x J : Counts m p) (addr : Labels m n p) (z : Sheet n (2^h) (Label p))
    (hm : m ≤ 2^p) (hr : regular q t g D (layout x J addr z)) :
    AllSet (questions S q D u (layout x J addr z)) (tables addr (F.make α)) ↔
      result S α (layout x J addr z) := by
  refine forall_congr' fun i => forall_congr' fun j => ?_
  change (∀ _ : useAt (describe x J addr i) j = true,
    yes (request S q D u (useAt (describe x J addr i) j) (describe x J addr i).2.1 (z i j))
      (routed addr (F.make α).1 i) (F.make α).2) ↔
    (∀ _ : useAt (describe x J addr i) j = true, reads S α (z i j) = true)
  refine forall_congr' fun hu => ?_
  have hleg := hr i j hu
  rw [hu]
  cases ha : addr i with
  | none => simp [describe,ha,useAt,primary,position] at hu
  | some a =>
    rcases a with ⟨k,l⟩
    simp only [fields,layout,describe,ha, ZMod.val_natCast_of_lt (l.isLt.trans_le hm)] at hleg
    simp only [routed,describe,ha,Option.map_some,Option.getD_some]
    exact F.correct α l (z i j) hleg

end HexagonV2.Ports
