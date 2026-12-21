import UnitaryQFT.Fourier.Packing

/-!
# Realizing the comparisons with extra registers

We keep k registers of q/2 bits each. XOR the selected high halves
into these registers immediately before and after the odd layer. In
the block with all extra registers zero this implements the test in
the formula for the reordered layers.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset
open scoped ComplexConjugate

variable {q k : ℕ}

private theorem layer_gram (L : Local q k) (hl : forward L) (u v : Pairs q k) :
    ((scanPairs L (k+1))ᴴ * scanPairs L (k+1)) u v =
      ∏ i, ∑ z : Pair q, conj (L i u z) * L i v z := by
  rw [Matrix.mul_apply, Fintype.prod_sum
    (fun (i : Fin (k+1)) (z : Pair q) => conj (L i u z) * L i v z)]
  refine sum_congr rfl fun w _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.star_def, unique_path L hl, unique_path L hl,
    map_prod, prod_mul_distrib]

private theorem column_inner (U : Sq (Word q)) (h : Uᴴ * U = 1) (u v : Word q) :
    (∑ z, conj (U z u) * U z v) = if u = v then (1:ℂ) else 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Matrix.one_apply] using congrArg (fun M => M u v) h

private theorem product_delta (u v : Pairs q k) :
    (∏ i, if u i = v i then (1:ℂ) else 0) = (1:Sq (Pairs q k)) u v := by
  rw [prod_boole, Matrix.one_apply]
  simp [funext_iff]

theorem odd_layer_iso (q k : ℕ) :
    IsIso (scanPairs (oddLocal q k false) (k+1)) := by
  apply isIso_gram
  ext u v
  rw [layer_gram _ (odd_forward _ _ _), ← product_delta]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [oddLocal, true_or, and_true]
  by_cases h : (u i).2 = (v i).2
  · simp only [h, apply_ite (starRingEnd ℂ), map_zero, ite_mul, zero_mul,
      ite_true, Fintype.sum_ite_eq']
    simp [column_inner _ (wordCoupling_gram _ _), Prod.ext_iff, h]
  · have hh : u i ≠ v i := fun e => h (congrArg Prod.snd e)
    rw [if_neg hh]
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    split_ifs <;> simp
    all_goals grind

theorem even_layer_iso (q k : ℕ) :
    IsIso (scanPairs (evenLocal q k) (k+1)) := by
  apply isIso_gram
  ext u v
  rw [layer_gram _ (even_forward _ _)]
  by_cases h : ∀ i, (u i).1 = (v i).1
  · rw [← product_delta]
    refine prod_congr rfl fun i _ => ?_
    have he : evenGate u i = evenGate v i := by
      unfold evenGate
      split
      · rw [h]
      · rfl
    rw [Fintype.sum_prod_type, sum_comm]
    simp only [evenLocal, he, h, apply_ite (starRingEnd ℂ), map_zero,
      ite_mul, zero_mul, ite_true, Fintype.sum_ite_eq']
    simp [evenGate_control, column_inner _ (wordCoupling_gram _ _), Prod.ext_iff, h]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hu : u ≠ v := fun e => hi (congrArg Prod.fst (congrFun e i))
    rw [Matrix.one_apply, if_neg hu]
    refine prod_eq_zero (mem_univ i) (sum_eq_zero fun z _ => ?_)
    unfold evenLocal
    split_ifs <;> simp
    all_goals grind

scoped instance bitVecFintype (n : ℕ) : Fintype (BitVec n) :=
  Fintype.ofEquiv (Fin (2^n)) ⟨BitVec.ofFin, BitVec.toFin, fun _ => rfl, fun _ => rfl⟩

abbrev Flags (q k : ℕ) := Fin k → BitVec (q/2)

def tag (u : Pairs q k) : Flags q k :=
  fun i => BitVec.ofNat (q/2) (high (u i.succ).1)

def xorTag (q k : ℕ) : Pairs q k × Flags q k ≃ Pairs q k × Flags q k :=
  let f : Pairs q k × Flags q k → Pairs q k × Flags q k :=
    fun x => (x.1, fun i => x.2 i ^^^ tag x.1 i)
  have inv : Function.Involutive f := by
    rintro ⟨x,a⟩
    simp [f, BitVec.xor_assoc]
  ⟨f, f, inv, inv⟩

theorem tag_check (even : q/2 + q/2 = q) (w u : Pairs q k) :
    tag w = tag u ↔ ∀ i, i = 0 ∨ high (u i).1 = high (w i).1 := by
  constructor
  · intro h i
    by_cases hi : i = 0
    · exact Or.inl hi
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    have hj := congrArg BitVec.toNat (congrFun h.symm j)
    simp only [tag, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (high_lt even _)] at hj
    exact Or.inr hj
  · intro h
    funext j
    unfold tag
    rw [(h j.succ).resolve_left (Fin.succ_ne_zero _)]

def markedOdd (q k : ℕ) : Sq (Pairs q k × Flags q k) :=
  (onLeft (scanPairs (oddLocal q k false) (k+1)) (Flags q k)).submatrix
    (xorTag q k) (xorTag q k)

theorem marked_block (even : q/2 + q/2 = q) (w u : Pairs q k) :
    markedOdd q k (w, 0) (u, 0) = scanPairs (oddLocal q k true) (k+1) w u := by
  have hx (x : Pairs q k) : xorTag q k (x, 0) = (x, tag x) := by
    change (x, fun i => (0 : BitVec (q/2)) ^^^ tag x i) = _
    simp
  rw [markedOdd, Matrix.submatrix_apply, hx, hx, onLeft_apply,
    unique_path _ (odd_forward _ _ _), unique_path _ (odd_forward _ _ _)]
  by_cases h : tag w = tag u
  · rw [if_pos h]
    refine prod_congr rfl fun i _ => ?_
    simp [oddLocal, (tag_check even w u).mp h i]
  · rw [if_neg h]
    rw [tag_check even] at h
    push Not at h
    obtain ⟨i,hi,hu⟩ := h
    exact (prod_eq_zero (mem_univ i) (by simp [oddLocal, hi, hu])).symm

/-- The gate on all paired words and comparison registers, before
restoring the output order. -/
def withFlags (q k : ℕ) : Sq (Pairs q k × Flags q k) :=
  onLeft (finalWords q k * scanPairs (evenLocal q k) (k+1)) (Flags q k) *
    markedOdd q k

def comparisonUnitary (q k : ℕ) : Sq (Register q k × Flags q k) :=
  (withFlags q k).submatrix
    ((pack q k false).prodCongr (Equiv.refl _))
    ((pack q k true).prodCongr (Equiv.refl _))

theorem comparison_iso (q k : ℕ) : IsIso (comparisonUnitary q k) := by
  have hm : IsIso (markedOdd q k) :=
    ((odd_layer_iso q k).onLeft (Flags q k)).coords _ _
  have hf := (isIso_gram _ (finalWords_gram q k)).mul (even_layer_iso q k)
  exact ((hf.onLeft _).mul hm).coords _ _

theorem comparison_block (q k : ℕ) (even : q/2 + q/2 = q) :
    (comparisonUnitary q k).submatrix (fun y => (y, 0)) (fun x => (x, 0)) =
      comparisonBlock q k := by
  ext y x
  change withFlags q k (pack q k false y, 0) (pack q k true x, 0) = _
  rw [comparisonBlock, reverseOutput, Matrix.submatrix_apply, twoLayers,
      ← Matrix.mul_assoc, withFlags, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  simp only [onLeft_apply, ite_mul, zero_mul, Fintype.sum_ite_eq, marked_block even]

/-- The ideal zero block after averaging over the two shifts. The only
premise is that the word size is even. -/
theorem ideal_comparisons (q k : ℕ) (even : q/2 + q/2 = q) :
    IsIso (comparisonUnitary q k) ∧
    shiftAverage (near q (2*(k+1))) (residual q (2*(k+1)))
      ((comparisonUnitary q k).submatrix (fun y => (y, 0)) (fun x => (x, 0))) =
      (1 - (loss q:ℂ))^k • qft (q*(2*(k+1))) ∧
    0 ≤ loss q ∧ loss q ≤ 2 * (1 + Real.log ((2:ℝ)^q)) / 2^(q/2) := by
  rw [comparison_block _ _ even]
  exact ⟨comparison_iso q k, averaged_comparisons q k even, (word_overlap q k even).2⟩

end UnitaryQFT
