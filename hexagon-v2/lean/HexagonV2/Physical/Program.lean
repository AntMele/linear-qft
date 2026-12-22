import HexagonV2.Schedule.Inverse
import UnitaryQFT.Wired.Adjoint
import UnitaryQFT.Wired.Hide

/-!
# Scheduled circuits with clean input and output slots

A circuit implements U in its zero block, on every physical layout.
A physical list must fit inside the assigned wires. The size bound
pays for both the number of gates and the number of work qubits.
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open scoped Classical in
def region (p : Place A n a) : Finset (Fin n) :=
  univ.filter (fun k => ¬ Outside p k)

omit [Fintype A] [DecidableEq A] in
theorem in_region {p : Place A n a} {k : Fin n} :
    k ∈ region p ↔ ¬ Outside p k := by simp [region]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem subset {p : Place A n a} {q : Place B n b} (h : ∀ k, Outside q k → Outside p k) :
    region p ⊆ region q := fun k hk => in_region.mpr (mt (h k) (in_region.mp hk))

def Builds (U : Sq A) (g d : ℕ) :=
  ∃ c : Wired.Circuit A, Has c U ∧ c.aux ≤ g ∧
    ∀ {N : ℕ} (p : Place A N c.aux), Placed (region p) (run (c.emit p)) g d

omit [Fintype A] [DecidableEq A] in
theorem Builds.mono (h : Builds U g d) (hg : g ≤ a) (hd : d ≤ b) : Builds U a b := by
  obtain ⟨c,hu,hc,h⟩ := h
  exact ⟨c,hu,hc.trans hg,fun p => (h p).mono (by exact fun _ hx => hx) hg hd⟩

theorem identity (A : Type) [Reg A] [DecidableEq A] : Builds (1 : Sq A) 0 0 := by
  refine ⟨Wired.empty A,empty_has A,le_rfl,?_⟩
  intro N p
  exact Placed.idle _ _ _

omit [Fintype A] [DecidableEq A] in
theorem Builds.adjoint (h : Builds U g d) : Builds Uᴴ (7*g) (7*d) := by
  obtain ⟨c,hu,hc,h⟩ := h
  refine ⟨Wired.adj c,hu.adj,show c.aux ≤ 7*g by omega,?_⟩
  intro N p
  simp only [Wired.adj,Binary.backwards_correct]
  exact (h p).inverse

omit [DecidableEq A] in
theorem Builds.seq (hu : Builds U g d) (hv : Builds V h t) : Builds (V * U) (g+h) (d+t) := by
  obtain ⟨c,hu,hc,pc⟩ := hu
  obtain ⟨r,hv,hr,pr⟩ := hv
  refine ⟨Wired.seq c r,hu.seq hv,Nat.add_le_add hc hr,?_⟩
  intro N p
  simp only [Wired.seq,run_append]
  exact ((pc (Wired.fst p)).mono (T:=region p) (subset (q:=p) (fun _ hk => ⟨hk.1,fun _ => hk.2 _⟩))
    le_rfl le_rfl).seq ((pr (Wired.snd p)).mono (T:=region p)
      (subset (q:=p) (fun _ hk => ⟨hk.1,fun _ => hk.2 _⟩)) le_rfl le_rfl)

end HexagonV2.Physical
