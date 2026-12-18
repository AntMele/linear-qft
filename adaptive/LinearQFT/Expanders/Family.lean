import LinearQFT.Expanders.Sorted

/-! A lossless family with constant degrees and a fixed size ratio, proved without an expander hypothesis. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

namespace Seed

variable (K : Seed) {p : ℕ}

theorem bounded (p : ℕ) : (K.graph p).Bounded (slots K.r) := by
  intro i
  refine le_trans (card_le_card_of_injOn (fun a => ((leftIndex p K.r).symm a).2)
    (t := (univ : Finset (Label K.r))) (by intro a _; exact mem_univ _)
    ?_) (card_univ.le)
  intro x hx y hy he
  rw [Finset.mem_coe,Decoder.Graph.mem_row] at hx hy
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  obtain ⟨b,_,hb⟩ := mem_image.mp hy
  have hh := (rightIndex p K.r).injective (ha.trans hb.symm)
  exact (leftIndex p K.r).symm.injective (K.row_unique hh he)

theorem subset (S : Decoder.Mask (count p K.r)) :
    (K.reach (S.image (leftIndex p K.r).symm)).image (rightIndex p K.r) ⊆
      (K.graph p).neighbors S := by
  intro i hi
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
  obtain ⟨z,hz,h⟩ := mem_biUnion.mp hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  refine mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨portIndex a,mem_univ _,?_⟩⟩
  simp only [address,Equiv.symm_apply_apply]

theorem expands (p : ℕ) : (K.graph p).Expands 1024 (μ * count p K.r) := by
  intro S hs
  have he := card_le_card (K.subset S)
  rw [card_image_of_injective _ (rightIndex p K.r).injective] at he
  have hh : ((S.image (leftIndex p K.r).symm).card:ℝ) ≤ μ * Fintype.card (Column p K.r) := by
    rw [card_image_of_injective _ (leftIndex _ _).symm.injective,
      Fintype.card_congr (leftIndex _ _),Fintype.card_fin]
    exact hs
  have hu := (K.reach_lower _ hh).trans he
  rw [card_image_of_injective _ (leftIndex _ _).symm.injective] at hu
  omega

theorem next (p : ℕ) : count (p+1) K.r = 4*count p K.r := by
  rw [count_power,count_power,show 96*K.r+(p+1)*2 = 2+(96*K.r+p*2) by omega,pow_add]
  rfl

def family : Decoder.Family where
  d := 1024
  D := slots K.r
  μ := μ
  size p := count p K.r
  checks p := rows p K.r
  G := K.graph
  ratio := 4
  pos := by decide
  mu_pos := mu_pos
  mu_le := mu_le
  first := by rw [count_power]; positivity
  growing p := by
    rw [K.next]
    have hh : 0 < count p K.r := by rw [count_power]; positivity
    omega
  gap p := (K.next p).le
  room p := (rows_room p K.positive).le
  regular := K.regular
  bounded := K.bounded
  expand := K.expands

end Seed

theorem lossless : Nonempty Decoder.Family :=
  seed_exists.map Seed.family

end LinearQFT.Expanders
