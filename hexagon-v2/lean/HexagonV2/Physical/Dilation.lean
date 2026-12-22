import HexagonV2.Physical.Restrict
import HexagonV2.Physical.Printed

/-!
# Exposing the work wires of a zero block

A circuit with a specified block can be used as a unitary, including
the private work of its subcircuits. Its list and its schedule do not
change. This is the unitary used for amplitude amplification.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open HexagonV2.Simulation

def fullOrder (e : Pos A ≃ Fin n) (a : ℕ) : Pos (A × Word a) ≃ Fin (n+a) :=
  (Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv

def record (e : Pos A ≃ Fin n) (a : ℕ) : A × Word a ≃ (Fin (n+a) → Bool) :=
  Reg.enc.trans (Equiv.arrowCongr (fullOrder e a) (Equiv.refl Bool))

omit [Fintype A] [DecidableEq A] in
theorem record_wire (e : Pos A ≃ Fin n) (a : ℕ) : Wiring (record e a) := by
  rintro ⟨i,u⟩
  exact ⟨(fullOrder e a).symm i,fun _ => rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem record_zero (e : Pos A ≃ Fin n) (a : ℕ) (x : A) :
    record e a (x,zeros (Word a)) = config e a x := by
  funext j
  change atBit (x,zeros (Word a)) ((fullOrder e a).symm j) = _
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  change atBit (x,zeros (Word a))
    ((Equiv.sumCongr e (Equiv.refl (Fin a))).symm
      (finSumFinEquiv.symm (finSumFinEquiv i))) = _
  rw [config,finSumFinEquiv.symm_apply_apply]
  cases i with
  | inl i => rfl
  | inr i =>
    change atBit (zeros (Word a)) i = false
    simp [atBit,zeros]

def dataOrder (n : ℕ) : Pos (Fin n → Bool) ≃ Fin n := Equiv.prodPUnit _

theorem data_config (n : ℕ) : config (dataOrder n) 0 = id := by
  funext x i
  exact (initial_holds (dataOrder n) 0).read x (i,())

theorem whole (l : List (Gate n)) (hg : l.length ≤ g) (hd : Scheduled l d) :
    Builds (run l) g d := by
  have hh := from_list (a:=0) (dataOrder n) (Nat.zero_le g) hg hd
  rw [data_config] at hh
  exact hh

theorem Builds.dilate (h : Builds U g d) :
    ∃ (a : ℕ) (M : Sq (A × Word a)), a ≤ g ∧ Builds M g d ∧ IsIso M ∧
      zeroBlock (init A (zeros (Word a))) M = U := by
  obtain ⟨a,l,ha,hg,hd,hu⟩ := h.list (Assembly.pos A)
  let r := record (Assembly.pos A) a
  refine ⟨a,_,ha,(whole l hg hd).view (record_wire (Assembly.pos A) a),?_,?_⟩
  · have hh := Twice.reorder_iso r (run_iso l)
    convert hh using 1
    ext x y
    exact (Twice.reorder_entry _ _ _ _).symm
  · rw [← hu]
    ext x y
    rw [Taylor.init_entry]
    simp only [Matrix.submatrix_apply,record_zero]

end HexagonV2.Physical
