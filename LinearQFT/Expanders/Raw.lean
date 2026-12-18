import LinearQFT.Expanders.Light

/-! Attach a copy of the local table to each endpoint and each walk position. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

abbrev Row (p r : ℕ) := (Axis × Point p) × Local.Check (bins r)
abbrev Port := Axis × Axis

namespace Seed
variable (K : Seed) {p : ℕ}

def edge (z : Column p K.r) (a : Port) : Row p K.r :=
  ((a.1,endpoint a.1 z),(a.2,K.table (z.2,a.2)))

theorem edge_injective (z : Column p K.r) : Function.Injective (K.edge z) := by
  intro i j h
  exact Prod.ext (congrArg (fun y => y.1.1) h) (congrArg (fun y => y.2.1) h)

theorem row_unique {x y : Column p K.r} {a b : Port}
    (h : K.edge x a = K.edge y b) (he : x.2 = y.2) : x = y := by
  have hh : (a.1,endpoint a.1 x) = (b.1,endpoint b.1 y) := congrArg Prod.fst h
  obtain ⟨hl,hu⟩ := Prod.mk.inj hh
  unfold endpoint at hu
  rw [hl,he] at hu
  exact Prod.ext ((walk _ _).injective hu) he

def reach (S : Finset (Column p K.r)) : Finset (Row p K.r) :=
  S.biUnion fun z => univ.image (K.edge z)

theorem reachable (S : Finset (Column p K.r)) (j : Axis) (y : Point p)
    (u : Local.Check (bins K.r)) :
    ((j,y),u) ∈ K.reach S ↔ u ∈ Local.checks K.table (cluster S j y) := by
  rcases u with ⟨l,b⟩
  constructor
  · intro h
    obtain ⟨z,hz,hu⟩ := mem_biUnion.mp h
    obtain ⟨⟨k,i⟩,_,he⟩ := mem_image.mp hu
    simp only [edge,Prod.mk.injEq] at he
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := he
    refine mem_image.mpr ⟨(z.2,i),?_,rfl⟩
    simp [Local.pairs,cluster,endpoint,hz]
  · intro h
    obtain ⟨⟨t,i⟩,hi,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    refine mem_biUnion.mpr ⟨((walk p (t j)).symm y,t),
      (mem_filter.mp (mem_product.mp hi).1).2,mem_image.mpr ⟨(j,i),mem_univ _,?_⟩⟩
    simp [edge,endpoint]

theorem reach_card (S : Finset (Column p K.r)) :
    (K.reach S).card = ∑ j, ∑ y, (Local.checks K.table (cluster S j y)).card := by
  have he : (K.reach S).card = ∑ z : Row p K.r, if z ∈ K.reach S then 1 else 0 := by
    simp [sum_ite_mem]
  rw [he,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp [reachable,sum_ite_mem]

theorem from_cluster (S : Finset (Column p K.r)) (j : Axis) (y : Point p) :
    30 * ((cluster S j y).card * (1-hit (heavy S j) y)) ≤
      ((Local.checks K.table (cluster S j y)).card:ℝ) := by
  rw [hit]
  split
  · simp
  · next h =>
    simp only [sub_zero,mul_one]
    have hn : ((cluster S j y).card:ℝ) ≤ Local.radius*slots K.r :=
      le_of_not_gt (fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩))
    exact_mod_cast K.good _ hn

theorem reach_lower (S : Finset (Column p K.r)) (hs : (S.card:ℝ) ≤ μ * Fintype.card (Column p K.r)) :
    900 * S.card ≤ (K.reach S).card := by
  have hh := mul_le_mul_of_nonneg_left (light_mass S K.tiny hs) (by norm_num : (0:ℝ) ≤ 30)
  have he := sum_le_sum (s := univ) (fun j _ =>
    sum_le_sum (s := univ) (fun y _ => K.from_cluster S j y))
  simp only [← mul_sum] at he
  rw [K.reach_card]
  have hu := hh.trans he
  rw [← mul_assoc,show (30:ℝ)*30 = 900 by norm_num] at hu
  exact_mod_cast hu

end Seed

end LinearQFT.Expanders
