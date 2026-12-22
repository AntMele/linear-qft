import HexagonV2.Frame.All
import UnitaryQFT.Listing.PlaceControl

/-!
# Distributing a control without serializing a layer

At each wire we reserve one control and one temporary qubit.
A gate uses the two extra qubits at its first wire. Disjoint gates
therefore remain disjoint.
-/

noncomputable section
namespace HexagonV2.Switch
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Listing HexagonV2.Physical HexagonV2.Schedule
open scoped Matrix.Norms.L2Operator
variable {A B C I : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] {c n N a d g k q : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Total (n : ℕ) := n+(n+n)
abbrev Triple (n : ℕ) := State n × State n × State n

def slots (n : ℕ) : Fin n ⊕ Fin n ⊕ Fin n ≃ Fin (Total n) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

def mark (i : Fin (Total n)) : Fin n :=
  Sum.elim id (Sum.elim id id) ((slots n).symm i)

def pins (i : Fin n) : Control.Site n (Total n) where
  data := Function.Embedding.inl.trans (slots n).toEmbedding
  flag := slots n (.inr (.inl i))
  temp := slots n (.inr (.inr i))
  sep := by simp
  control := by simp
  clean := by simp

def first : Gate n → Fin n
  | .H i | .T i | .CNOT i _ _ => i

theorem member (v : Gate n) : first v ∈ touches v := by
  cases v <;> simp [first,touches]

def cluster (v : Gate n) : Finset (Fin (Total n)) :=
  univ.filter (fun i => mark i ∈ touches v)

theorem data_mem (v : Gate n) (i : Fin n) (hi : i ∈ touches v) :
    (pins (first v)).data i ∈ cluster v := by
  simp [cluster,mark,pins,hi]

theorem flag_mem (v : Gate n) : (pins (first v)).flag ∈ cluster v := by
  simp [cluster,mark,pins,member]

theorem temp_mem (v : Gate n) : (pins (first v)).temp ∈ cluster v := by
  simp [cluster,mark,pins,member]

theorem isolated {v w : Gate n} (h : Disjoint (touches v) (touches w)) :
    Disjoint (cluster v) (cluster w) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact Finset.disjoint_left.mp h (mem_filter.mp hi).2 (mem_filter.mp hj).2

end HexagonV2.Switch
