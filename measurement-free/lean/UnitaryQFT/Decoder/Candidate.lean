import UnitaryQFT.Decoder.Exclude
import UnitaryQFT.Decoder.SortDrop

/-! Reconstruction starts with the symmetric difference between
the incoming records and the stored flips at this scale. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff
variable {u t k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

theorem addTable_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun z : Table P u × Table P u => z.1+z.2) (3600 * price I u) := by
  let f (z : Table P u × Table P u) (j : Place P u) := z.1 j + z.2 j
  have hc := Computes.assemble (f:=f) (fun j => (Sort.total_add (8*u) (8*u)).pre
    (projPair ((Sort.get_proj j).comp Projection.fst) ((Sort.get_proj j).comp Projection.snd)))
  have hp : addBudget (8*u+1) + 8*u*addBudget 1 ≤ 400 * (1+8*u)^3 := by
    have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
    unfold addBudget
    omega
  have hh := Nat.mul_le_mul (place_count hs) hp
  rw [show 9*rows I u * (400*(1+8*u)^3) = 3600*price I u by unfold price; ring] at hh
  exact hc.mono hh

def candidateCounts (P : Partitions I) (u : ℕ) (z : Banks P (u+1) × Banks P u) :=
  let x := descend P u z.1
  histogram P u (excludeList (x,z.2)) + histogram P u (excludeList (z.2,x))

theorem candidate_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (candidateCounts P u) (65000000 * price I u) := by
  have hx := ((descend_cost hs).pre Projection.fst).pair
    (Computes.proj (Projection.snd (B:=Banks P u)))
  have hh := (exclude_cost hg hs).seq (histogram_cost hg hs)
  have he := (hh.pair (hh.pre (projPair Projection.snd Projection.fst))).seq (addTable_cost hs)
  exact (hx.seq he).mono (by omega)

theorem candidate_eq (D : P.Refinement) (hp : Prefix P) (hu : 1 ≤ u)
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {E F : Finset I} {a b : I → Color} (he : P.Fits (u+1) E a) (hf : P.Fits u F b) :
    candidateCounts P u (record P (u+1) (P.store (u+1) E a),record P u (P.store u F b))
      = counts P u (E ∆ F) := by
  have he' : P.Fits u E a := fun i hi j hj hh hb =>
    he i hi j hj hh (P.nested D hu (Nat.le_succ _) _ _ hb)
  have h₁ : P.Fits u (E \ F) a := fits_restrict he' sdiff_subset (fun _ _ => rfl)
  have h₂ : P.Fits u (F \ E) b := fits_restrict hf sdiff_subset (fun _ _ => rfl)
  have hd : Disjoint (E \ F) (F \ E) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  simp only [candidateCounts,descend_store D hp hu hs he,exclude_eq hs he' hf,
    exclude_eq hs hf he',histogram_eq h₁,histogram_eq h₂,← counts_add P u hd]
  rfl

theorem candidate_step (D : P.Refinement) (hp : Prefix P)
    (hs : ∀ c i, (P.bucket (u+1) c i).card = 2^(8*(u+1)))
    (hu : u < t) (E : Finset I) (good : P.bad E t = ∅) :
    candidateCounts P (u+1) (restored P t (u+1) (P.residual E (u+1)),
      record P (u+1) (P.toRecords (u+1) (P.checks (P.residual E u) (u+1)))) =
        counts P (u+1) (P.residual E u) := by
  have fit := P.assign_fit D (P.residual_subset E (u+1))
    (n:=t-(u+1)) (by rwa [Nat.add_sub_of_le hu])
  have hr : P.toRecords (u+1) (P.checks (P.residual E u) (u+1)) =
      P.store (u+1) (P.flips (u+1) (P.residual E u)) (P.voter (u+1) (P.residual E u)) := by
    simp only [toRecords,checks_report,flips,votes]
    rfl
  rw [hr,restored,candidate_eq D hp (by omega) hs fit (P.flips_fit _ _)]
  have h : P.residual E (u+1) ∆ P.flips (u+1) (P.residual E u) = P.residual E u := by
    simp [Partitions.residual,flips]
  rw [h]

end UnitaryQFT.Voting.Grid
