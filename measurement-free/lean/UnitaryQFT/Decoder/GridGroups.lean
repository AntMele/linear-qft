import UnitaryQFT.Decoder.GridPasses
import UnitaryQFT.Decoder.Descend
import UnitaryQFT.Synthesis.GroupCost

/-! The concrete family used for the recursive code. Every property
used by the forward and backward passes holds for the same partitions,
including the prefix conversion at a change of scale. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions Decoder Orbit
open Encoding hiding Bits
open scoped Classical
variable {K t : ℕ}

theorem concrete_prefix (t : ℕ) [Fintype ColorField] :
    ∃ (P : Partitions (Position t)) (m : Mate (Position t)),
      Nonempty P.Refinement ∧ P.Separated m t ∧ Prefix P ∧
      (∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) ∧
      (∀ u ≤ t, ∀ c d, ∀ h : c ≠ d, Nonempty (Layout P u h)) := by
  obtain ⟨α,hα⟩ := nine_colors
  have ha := move_free (t:=t) hα
  obtain ⟨p,hp⟩ := ha.coordinates
  let P := partition ha hp
  have hs : ∀ u c i j, P.Step u c i j → ∃ x : AddressBits t,
      (∀ l : Fin (8*t), 8*u ≤ l.val → x l = 0) ∧ moveBy α c i x = j := by
    intro u c i j hj
    obtain ⟨y,hy⟩ := mem_fiber.mp hj.1
    refine ⟨low u t y,fun l hl => ?_,hy⟩
    exact dif_neg (not_lt.mpr hl)
  obtain ⟨m,hm⟩ := separated_of_moves hα P hs
  exact ⟨P,m,⟨refineBuckets ha hp⟩,hm,orbit_prefix ha hp,fun _ hu => ha.size hu,
    fun _ hu _ _ h => layout hα hp hu h⟩

private theorem gate_group {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}
    {P : Partitions I} {m : Mate I} {t : ℕ}
    (hi : Fintype.card I = 2^(128*(t*(t+1))))
    (sep : P.Separated m t) (hk : 0 < k) (hkt : k ≤ 2^(2^t))
    (hs : ∀ c i, (P.bucket 1 c i).card = 256)
    (F : P.Passes t) (hF : ∑ i ∈ Icc 1 t, F.cost i ≤ coefficient K * Fintype.card I) :
    Readout.GroupCost k t (coefficient K+415) := by
  have hc : Fintype.card Location = 9 := by simp [Location]
  refine ⟨I,P.Side,inferInstanceAs (Fintype I),inferInstanceAs (DecidableEq I),
    inferInstanceAs (Fintype P.Side),inferInstanceAs (DecidableEq P.Side),
    hi,?_,F.protectedChecks sep hk hkt,F.sparse sep hk hkt hs,
    F.checks_cost sep hk hkt hs hF⟩
  rw [Fintype.card_prod,hc]
  exact P.row_count hs

theorem linearGroups (back : ∀ {I : Type} [Fintype I] [DecidableEq I]
    {P : Partitions I} {t : ℕ}, P.Refinement → Prefix P →
    (∀ u ≤ t, ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h)) →
    (∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) → Backward P t K) :
    Readout.LinearGroups (coefficient K+415) := by
  intro k t ht hk hkt
  letI : Fintype ColorField := Fintype.ofFinite _
  obtain ⟨P,m,⟨D⟩,sep,hp,hs,hg⟩ := concrete_prefix t
  obtain ⟨F,hF⟩ := checks D hg hs (back D hp hg hs)
  exact gate_group (position_count t) sep hk hkt (hs 1 ht) F hF

end UnitaryQFT.Voting.Grid
