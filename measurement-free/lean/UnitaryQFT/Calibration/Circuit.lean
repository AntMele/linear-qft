import UnitaryQFT.Calibration.Collect
import UnitaryQFT.Product.Average
import UnitaryQFT.Encoding.GroupBitsTests
import UnitaryQFT.Synthesis.Direct

noncomputable section
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT LinearQFT.Circuit Exact Finset Matrix Encoding Product Shifts
open scoped ComplexConjugate

/-! Each refinement of the classical table is the zero block of a
circuit. The phase factor in the table comes from the same input
on the row and column of the supplied gate list. -/
variable {s n d g : ℕ}

def matrix (A : Table.Data s) : Sq (Shift s) := diagonal fun z => A z.1 z.2

private theorem pairProjection (h : 2*s ≤ n) :
    Projection (fun z : Shift s => Seed.pairBits n z.1 z.2) := by
  rintro ⟨i,_⟩
  by_cases hi : i.val < s
  · right
    refine ⟨Sum.inl ⟨i.val,hi⟩,fun z => ?_⟩
    exact Seed.pair_left h z.1 z.2 ⟨i.val,hi⟩
  by_cases hj : i.val < 2*s
  · right
    refine ⟨Sum.inr ⟨i.val-s,by omega⟩,fun z => ?_⟩
    change Seed.pairBits n z.1 z.2 i = bit z.2 (i.val-s)
    simp [Seed.pairBits,hi,hj,bit]
  exact Or.inl ⟨false,fun z => Seed.pair_clean z.1 z.2 i (by omega)⟩

theorem raw_block (h : 2*s ≤ n) (gs : List (Gate n)) :
    Compiles (matrix (value (Seed.raw s gs) gs.length)) (gs.length+3*n) := by
  rw [Seed.raw_correct]
  simpa only [width_array, width_bool,Fintype.card_fin,mul_one,max_eq_left (Nat.zero_le _)]
    using pull_compiles (pairProjection h) (Compiles.of_gate (run_alphabet gs).gates_three)

def corr (A : Table.Data s) : Table.Data s := fun x y =>
  (∑ t, A (x+t) y * conj (A t y)) / 2^s

theorem corr_block {A : Table.Data s} (h : Compiles (matrix A) g) :
    Compiles (matrix (corr A)) (2*g+377*s+8) := by
  have hx : Projection (fun z : Shift s × Word s => z.1.1) :=
    Projection.fst.comp Projection.fst
  have hy : Projection (fun z : Shift s × Word s => z.1.2) :=
    Projection.snd.comp Projection.fst
  have ht : Projection (fun z : Shift s × Word s => z.2) := Projection.snd
  have ha := computed_pull ((sum_words hx ht).pair (Computes.proj hy)) h
  have hb := pull_compiles (projPair ht hy) h.adjoint
  have hc := ha.mul hb
  simp only [pull,matrix,diagonal_apply_eq,conjTranspose_apply,diagonal_mul_diagonal,
    Shift,width_prod,width_word,addBudget] at hc
  exact (fair_average hc).mono (by omega)

section
variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]

theorem half_block : Compiles (diagonal (fun _ : A => (1:ℂ)/2)) 2 := by
  have he : wordHadamards 2 0 0 = 1/2 := by
    have hh := congrFun (wordHadamards_apply 2) 0
    simpa [mul_basis,plus,sc, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)] using hh
  apply Compiles.of_aux ((wordHadamards_gates 2).right A) (by simp [width_word])
    le_rfl (by decide)
  intro x y
  simp [onRight_apply,he,zeros_word,diagonal_apply]

theorem cubic_block {f : A → ℂ} (h : Compiles (diagonal f) g) :
    Compiles (diagonal (fun z => f z*(3-f z*conj (f z))/2)) (303*(g+2)+300) := by
  have ht := h.mul half_block
  rw [diagonal_mul_diagonal] at ht
  obtain ⟨w,hw,U,hu,he⟩ := ht
  refine ⟨w,by omega,_,(amplification_cost hu).mono (by omega) (by omega),?_⟩
  rw [amplify_cubic (init_iso _) hu.iso,he,diagonal_conjTranspose,
    diagonal_mul_diagonal,diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [Pi.star_apply]
    ring
  · simp [hij]

end

theorem update_block {A : Data s} (h : Compiles (matrix (value A d)) g) :
    Compiles (matrix (value (update A d) (nextDen s d)))
      (303*(2*g+377*s+8+2)+300) := by
  have hc := cubic_block (corr_block h)
  simpa only [matrix,value,update_correct,Table.update,Table.Counted.average,
    Table.Counted.read,Table.Counted.times,Table.Counted.reflect,Table.Counted.amplify,
    corr] using hc

end UnitaryQFT.Preprocessing.Calibration
