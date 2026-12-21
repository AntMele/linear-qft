import UnitaryQFT.Calibration.Word
import UnitaryQFT.Phases.Construction

/-! The polynomial returned by the table calculation is precisely the
one whose power multiplies the ideal phase product in the signed average. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Calibration
open LinearQFT LinearQFT.Circuit Exact Finset Matrix Encoding Product Shifts
open scoped ComplexConjugate

variable {s n d g : ℕ}

open scoped Matrix.Norms.L2Operator
open Batch

theorem local_cost (C p j : ℕ) (gs : List (Gate n)) :
    (localMean C p j gs).cost = (Seed.finish C p gs j).cost +
      price (subword (Seed.exponent C) p) (rate C j*(p+1)) := by
  simp only [localMean,tab_cost,precision_eq]

/-- From a seed list to the calibration polynomial. The bit bound
counts the simulation, all table updates and coefficient generation. -/
theorem from_seed (C : ℕ) :
    ∃ j K : ℕ, ∀ {p n : ℕ} (gs : List (Gate n)),
      let s := subword (Seed.exponent C) p
      16*divisor (Seed.exponent C) ≤ p+1 →
      2*s ≤ n → n ≤ C*s → gs.length ≤ C*s →
      (∀ x y, ‖Seed.diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s) →
      let L := localMean C p j gs
      L.cost ≤ K*2^p ∧
      L.out.Valid (2*Dyadic.wordWidth p) (multiplier C j * s) ((rate C j+2)*(p+1)) := by
  obtain ⟨j,K,hK⟩ := Seed.short_tables C 1024
  obtain ⟨k,hk⟩ := price_budget (Seed.exponent C) (rate C j)
  refine ⟨j,3*K+k,?_⟩
  intro p n gs s hp hn hn' hg he L
  have hb : 2*Dyadic.wordWidth p ≤ 1024*(p+1) := by
    have := (Dyadic.word_range p).2
    omega
  obtain ⟨hc,hf,ha⟩ := hK gs hp hb hn hn' hg he
  constructor
  · rw [← Seed.generate_cost] at hc
    unfold L
    rw [local_cost,add_mul (3*K) k,mul_assoc 3 K]
    exact Nat.add_le_add ((Seed.finish_cost _ _ _ _).trans (Nat.mul_le_mul_left _ hc))
      (hk (by omega) le_rfl)
  · apply local_valid C p j gs hp hn hn' hg
    · simp only [Seed.finish_out,Seed.generate_out]
      exact Seed.axisCell_fits hf
    · dsimp only
      intro x y
      simp only [Seed.finish_out,Seed.generate_out,value,Seed.axisCell_val]
      split
      · next hz => rcases hz with rfl|rfl <;> simp
      · exact ha x y

/-- The selected list supplies all the hypotheses of the table pass.
The search that selects it is excluded from this counter. -/
theorem selected_local :
    ∃ C j K : ℕ, ∀ {p : ℕ}, 16*divisor (Seed.exponent C) ≤ p+1 →
      let s := subword (Seed.exponent C) p
      let L := localMean C p j (Seed.select C s)
      L.cost ≤ K*2^p ∧
      L.out.Valid (2*Dyadic.wordWidth p) (multiplier C j * s) ((rate C j+2)*(p+1)) := by
  obtain ⟨g,hg⟩ := Product.Cyclic.Fixed.product_linear
  let C := 2+2*g
  obtain ⟨j,K,hK⟩ := from_seed C
  refine ⟨C,j,K,?_⟩
  intro p hp s L
  have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  obtain ⟨hn,hn',hl,he⟩ := Seed.select_spec (Seed.physical hg hs)
  exact hK _ hp hn hn' hl he

variable {I R K Ω : Type} [Fintype I] [Fintype R] [Fintype K] [Fintype Ω] [Nonempty Ω]
  [DecidableEq I] [DecidableEq R] [DecidableEq K] {α : ℝ} {C B v : ℕ}

theorem Local.Valid.product {L : Local s} (h : L.Valid B g v)
    {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
    (hc : Codes α C G H E) (M : Ω → Matrix (Groups R) (Groups R) ℤ)
    (rows : Finset (Groups R) → Finset (Groups R))
    (hr : ∀ S, ∀ i ∈ rows S, i.2.1 = true)
    (hB : 0 < B) (hsize : (C:ℝ) ≤ B * α) (hs : s ≤ B) :
    let t := cutoff α (Fintype.card I)
    ‖batch t G H M E rows (fun z => L.amplitude z.1 z.2) -
      ((3/4:ℂ) * L.mean ^ Fintype.card (I ⊕ Groups R)) •
         diagonal (ideal : Input I s → ℂ)‖ ≤ 1 / 2^(B*(t+1)) := by
  have he : Batch.localGate L.loss = fun z => L.amplitude z.1 z.2 :=
    funext (local_eq L.entries L.den)
  rw [h.mean_eq,←he]
  refine hc.error M rows hr hB hsize hs L.loss ?_ (residual_norm h.contraction) ?_
  · intro y
    change L.amplitude 0 y * conj (χ (0*y)) = _
    simp [(h.axis y).2]
  · intro b
    rw [Local.loss,residual_error]
    exact h.accuracy b.1 b.2

end UnitaryQFT.Preprocessing.Calibration
