import UnitaryQFT.Product.RepresentShared

/-! The shared-register correlation in Appendix G.3, followed by the
second scalar correlation. Fixing the first input in the latter uses
the symmetry of the bilinear phase. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Cyclic.Modular
open scoped ComplexConjugate
variable {Y J I : Type} [Reg Y] [Reg J] [Fintype Y] [Fintype J] [Fintype I]
  [DecidableEq Y] [DecidableEq J] [DecidableEq I] {g m : ℕ}

local notation "G" => W m I

omit [Fintype Y] [DecidableEq Y] in
private theorem next_cost :
    Computes (fun z : (G × Y) × G => (z.2+z.1.1,z.1.2)) (Fintype.card I * addBudget m) := by
  let A := (G × Y) × G
  have ha (i : I) : Projection (fun z : A => z.2 i) :=
    fun j => .inr ⟨Sum.inr (i,j),fun _ => rfl⟩
  have hb (i : I) : Projection (fun z : A => z.1.1 i) :=
    fun j => .inr ⟨Sum.inl (Sum.inl (i,j)),fun _ => rfl⟩
  have hc (i : I) := sum_words (ha i) (hb i)
  have hh : Computes (fun z : A => z.2+z.1.1) (Fintype.card I * addBudget m) :=
    Computes.assemble hc
  exact hh.pair (Computes.proj (Projection.snd.comp Projection.fst))

omit [DecidableEq I] in
theorem phase_cancel (x y t : G) : wave (t+x) y * conj (wave t y) = wave x y := by
  rw [wave_swap,wave_add,wave_swap t y,Residual.conjugate,mul_right_comm,← wave_add]
  simp [wave,dotProduct_comm]

theorem correlation (f : Y → J → G → ℂ) (scale : Y → G)
    {U : Sq ((G × Y) × J)} (hu : Compiles U g)
    (he : ∀ x y j, U ((x,y),j) ((x,y),zeros J) = wave x (scale y) * f y j x) :
    Compiles (diagonal (fun z : G × Y => wave z.1 (scale z.2) * Residual.shared (f z.2) z.1))
      (2*g + Fintype.card I*(371*m+8) + 6*width Y + width J) := by
  have hh : Projection (fun z : (G × Y) × G => (z.2,z.1.2)) :=
    projPair Projection.snd (Projection.snd.comp Projection.fst)
  have hc := uniform_cost (shared_cost next_cost (Computes.proj hh) hu)
  convert hc using 1
  · congr 1
    funext z
    simp only [he,map_mul,Residual.shared,Residual.ac,← sum_div,← mul_div_assoc]
    rw [sum_comm]
    congr 1
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm,phase_cancel]
  · simp only [width_prod,W,width_array,width_word,addBudget]
    ring

/-- After taking the scalar zero block, separate work registers are
used for the next pair of calls. -/
theorem second_cost (f : G → G → ℂ) {U : Sq (G × G)} (hu : Compiles U g)
    (he : ∀ x y, U (x,y) (x,y) = wave x y * f x y) :
    Compiles (diagonal (fun z : G × G => wave z.1 z.2 * Residual.ac (f z.1) z.2))
      (2*g + Fintype.card I*(377*m+8)) := by
  have hc := (hu.view (Wiring.comm _ _)).left Unit
  have h := correlation (fun x (_ : Unit) y => f x y) id hc (by
    intro x y j
    rw [onLeft_apply,submatrix_apply]
    simp [he,wave_swap x y])
  have hz := h.view (Wiring.comm _ _)
  convert hz using 1
  · ext i j
    simp only [submatrix_apply,diagonal_apply,Prod.swap_inj,
      Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,id_eq,Residual.shared,Fintype.sum_unique]
    rw [wave_swap i.2 i.1]
  · simp only [width_unit,W,width_array,width_word]
    ring


def mixed (f : G → G → J → G → ℂ) (x y : G) :=
  (∑ z, Residual.shared (f z y) x) / Fintype.card G

def both (f : G → G → J → G → ℂ) (x y : G) := Residual.ac (mixed f x) y

/-- Average over the common outer shift only after the two transcript
registers have been paired. -/
theorem first_cost (f : G → G → J → G → ℂ)
    {U : Sq ((G × G × G) × J)} (hu : Compiles U g)
    (he : ∀ x y z j, U ((x,y,z),j) ((x,y,z),zeros J) = wave x y * f z y j x) :
    Compiles (diagonal (fun z : G × G => wave z.1 z.2 * mixed f z.1 z.2))
      (2*g + Fintype.card I*(386*m+8) + width J) := by
  have hc := correlation (fun z : G × G => f z.2 z.1) Prod.fst hu
    (fun x z j => he x z.1 z.2 j)
  have he' : Compiles (diagonal (fun w : (G × G) × G =>
      wave w.1.1 w.1.2 * Residual.shared (f w.2 w.1.2) w.1.1))
      (2*g + Fintype.card I*(371*m+8) + 6*width (G × G) + width J) := by
    convert hc.view (Wiring.assoc G G G) using 1
    ext x y
    simp only [submatrix_apply,diagonal_apply,Equiv.apply_eq_iff_eq]
    rfl
  convert uniform_cost he' using 1
  · simp only [mixed,mul_div_assoc,← Finset.mul_sum]
  · simp only [width_prod,W,width_array,width_word]
    ring

/-- Four calls suffice for the two correlations and the shared average.
This identity is exact on the zero block regardless of any unspecified
entries of the given circuit. -/
theorem both_cost (f : G → G → J → G → ℂ)
    {U : Sq ((G × G × G) × J)} (hu : Compiles U g)
    (he : ∀ x y z j, U ((x,y,z),j) ((x,y,z),zeros J) = wave x y * f z y j x) :
    Compiles (diagonal (fun z : G × G => wave z.1 z.2 * both f z.1 z.2))
      (4*g + Fintype.card I*(1149*m+24) + 2*width J) := by
  have hc := second_cost (mixed f) (first_cost f hu he) (fun _ _ => diagonal_apply_eq _ _)
  convert hc using 1
  ring

end UnitaryQFT.Product.Represent
