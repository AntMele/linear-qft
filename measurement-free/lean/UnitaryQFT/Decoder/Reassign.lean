import UnitaryQFT.Decoder.Candidate
import UnitaryQFT.Decoder.SortLift
import UnitaryQFT.Decoder.GridPasses

/-! The full backward pass of Appendix F. Assign the isolated
positions, recurse on the rest and return those assignments to
their child buckets. The circuit has the same cost on failure. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff
variable {u t k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

set_option maxHeartbeats 1000000

def reassign (D : P.Refinement) : (u : ℕ) → ℕ → Table P (u+1) → Banks P (u+1)
  | _, 0, _ => zeros _
  | u, n+1, x =>
    let z := stepDrop D u x
    joinRecords (z.1,descend P (u+1) (reassign D (u+1) n z.2))

theorem reassign_eq (D : P.Refinement) (hp : Prefix P)
    (hs : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {E S : Finset I} (good : P.bad E t = ∅) (hS : S ⊆ P.bad E u)
    {n : ℕ} (hn : u+n = t) :
    reassign D u n (counts P (u+1) S) =
      record P (u+1) (P.store (u+1) S (P.assign u n S)) := by
  induction n generalizing u S with
  | zero =>
    rw [Nat.add_zero] at hn
    rw [hn,good] at hS
    rw [subset_empty.mp hS,reassign]
    funext j
    simp [record,store]
  | succ n ih =>
    have h₀ := hs (u+1) (by omega)
    have h₁ := P.leftover_bad hS
    have h₂ : u+1+n = t := by omega
    have h₃ := P.assign_fit D h₁ (n:=n) (by rwa [h₂])
    have h₄ := P.assign_fit D hS (n:=n+1) (by rwa [hn])
    rw [reassign,stepDrop_eq D u _ h₀]
    simp only [ih h₁ h₂,descend_store D hp (by omega) h₀ h₃]
    rw [show P.assign u (n+1) S = fun i => if i ∈ P.leftOver (u+1) S then
      P.assign (u+1) n (P.leftOver (u+1) S) i else least (P.isolated (u+1) S i) by
        funext i; rw [assign]] at h₄ ⊢
    exact join_store h₀ (filter_subset _ _) h₄

theorem reassign_cost (D : P.Refinement)
    (hg : ∀ u ≤ t, ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {n : ℕ} (hn : u+n = t) :
    Computes (reassign D u n) (∑ v ∈ Icc (u+1) t, 14000000 * price I v) := by
  induction n generalizing u with
  | zero =>
    rw [Icc_eq_empty (by omega),sum_empty]
    exact .proj (Projection.const _)
  | succ n ih =>
    have h₀ := hs (u+1) (by omega)
    have hh := (ih (u:=u+1) (by omega)).seq (descend_cost h₀)
    have hc := (stepDrop_cost D u (hg (u+1) (by omega)) h₀).seq
      (((Computes.proj Projection.fst).pair (hh.pre Projection.snd)).seq (join_cost h₀))
    have he : Icc (u+1) t = insert (u+1) (Icc (u+1+1) t) := by
      ext i
      simp only [mem_insert,mem_Icc]
      omega
    rw [he,sum_insert (by simp)]
    apply hc.mono
    omega

theorem reconstruction (D : P.Refinement) (hp : Prefix P)
    (hg : ∀ u ≤ t, ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Backward P t 79000000 := by
  intro u hu
  have hc := (candidate_cost (hg (u+1) hu) (hs (u+1) hu)).seq
    (reassign_cost D hg hs (Nat.add_sub_of_le hu.le))
  refine ⟨_,hc.mono ?_,?_⟩
  · have hh : 65000000 * price I (u+1) ≤ ∑ v ∈ Icc (u+1) t, 65000000 * price I v :=
      single_le_sum (f:=fun v => 65000000 * price I v) (fun _ _ => Nat.zero_le _)
        (mem_Icc.mpr ⟨le_rfl,hu⟩)
    rw [show (79000000:ℕ) = 65000000+14000000 by decide]
    simp only [add_mul,sum_add_distrib]
    exact Nat.add_le_add_right hh _
  · intro E he
    rw [candidate_step D hp (hs (u+1) hu) hu E he]
    exact reassign_eq D hp hs he (P.residual_subset _ _) (Nat.add_sub_of_le hu.le)

end UnitaryQFT.Voting.Grid
