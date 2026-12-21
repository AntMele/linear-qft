import Bridge.Program
import Bridge.Route

/-! Specialize the simulation to the input wires and return every output there. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

private theorem drop_unit {w : ℕ} {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    (x : Place w (A × Unit)) (M : Sq A) :
    enc x * onLeft M Unit * pull (fun a : A => (a, zeros Unit)) = enc (fst x) * M := by
  ext i a
  rw [pulled, left_entry, Matrix.mul_apply]
  simp only [enc, col, of_apply, loc_zero]

/-- With the empty spectator, only the outcome-dependent final wire placement
remains to be corrected. Routing costs at most one swap per data qubit. -/
private theorem physical_of_sim {n g a : ℕ} {F : Process (Word n) (Word n)}
    (hs : Sim F g a) :
    ∃ A : AC (n+a), A.maxGates ≤ g+n ∧
      (A.krausList.map (fun K => K * input n a)).Perm
        ((Finset.univ : Finset F.Outcome).toList.map (fun i => input n a * F.K i)) := by
  obtain ⟨x, hx⟩ := enlarge (initial n a) Unit (by simp)
  obtain ⟨y, _, hr⟩ := hs (R := Unit) (w := n+a) (by simp) x
  have hin : enc x * pull (fun t : Word n => (t, zeros Unit)) = input n a := by
    rw [← enc_initial, ← hx]
    exact enc_pull (loc_zero x)
  have run := hr.mul (pull (fun t : Word n => (t, zeros Unit)))
  simp only [hin, drop_unit] at run
  have finish (i : F.Outcome) : Step (enc (fst (y i)) * F.K i) (input n a * F.K i) n := by
    rw [← enc_initial]
    exact (route _ _).mul _
  exact (run.finish finish).physical

theorem physical {n P g s r : ℕ} {F : Process (Word n) (Word n)}
    (h : Program P F g s r) :
    ∃ A : AC (n+(s+r)), A.maxGates ≤ 2*(g+r)+n ∧
      (A.krausList.map (fun K => K * input n (s+r))).Perm
        ((Finset.univ : Finset F.Outcome).toList.map (fun i => input n (s+r) * F.K i)) :=
  physical_of_sim (translate h)

end LinearQFT.Bridge
