import UnitaryQFT.Fourier.Loss

/-!
# Unique paths for the two orders of couplings

A local operation changes one pair. Its coefficients may depend on
later pairs. The product in increasing time order then has a unique
intermediate configuration at every cut.
-/

noncomputable section
namespace UnitaryQFT
open LinearQFT Matrix Finset

variable {q k : ℕ}

abbrev Local (q k : ℕ) := Fin (k+1) → Pairs q k → Pair q → ℂ

/-- Gate i can read other pairs but can change only pair i. -/
def localGate (L : Local q k) (i : Fin (k+1)) : Sq (Pairs q k) :=
  Matrix.of fun w u => if ∀ j, j ≠ i → w j = u j then L i u (w i) else 0

def forward (L : Local q k) : Prop :=
  ∀ (i j : Fin (k+1)), i.val < j.val → ∀ u v, L j (Function.update u i v) = L j u

/-- The suffix starting just after the first n pairs. -/
def suffixMatrix (L : Local q k) (n : ℕ) : Sq (Pairs q k) :=
  Matrix.of fun w u =>
    if ∀ i, i.val < n → w i = u i then
      ∏ j : Fin (k+1) with n ≤ j.val, L j u (w j)
    else 0

theorem suffix_step (L : Local q k) (hl : forward L) (i : Fin (k+1)) :
    suffixMatrix L (i.val+1) * localGate L i = suffixMatrix L i.val := by
  ext w u
  let m := Function.update u i (w i)
  rw [Matrix.mul_apply, sum_eq_single_of_mem m (mem_univ _)]
  · have eq : (∀ j : Fin (k+1), j.val < i.val+1 → w j = m j) ↔
        (∀ j : Fin (k+1), j.val < i.val → w j = u j) := by
      constructor
      · intro h j hj
        have hn : j ≠ i := by omega
        simpa [m, hn] using h j (by omega)
      · intro h j hj
        by_cases hn : j = i
        · subst j; simp [m]
        simp [m, hn, h j (by omega)]
    have hv (j : Fin (k+1)) (h : j ≠ i) : m j = u j := Function.update_of_ne h _ _
    simp only [suffixMatrix, localGate, Matrix.of_apply, if_pos hv, eq]
    split
    · have hset : univ.filter (fun j : Fin (k+1) => i.val ≤ j.val) =
          insert i (univ.filter (fun j : Fin (k+1) => i.val+1 ≤ j.val)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      rw [hset, prod_insert (by simp), mul_comm, show m i = w i by simp [m]]
      congr 1
      refine prod_congr rfl fun j hj => ?_
      rw [show L j m = L j u from hl i j (mem_filter.mp hj).2 u _]
    · simp
  · intro v _ hn
    simp only [suffixMatrix, localGate, Matrix.of_apply]
    split_ifs with h h' <;> try simp
    exfalso
    apply hn
    funext j
    by_cases hj : j = i
    · subst j
      simp [m, h i (by omega)]
    simp [m, hj, h' j hj]

/-- Matrix product in circuit order. The first pair acts first. -/
def scanPairs (L : Local q k) : ℕ → Sq (Pairs q k)
  | 0 => 1
  | n+1 => if h : n < k+1 then localGate L ⟨n,h⟩ * scanPairs L n else scanPairs L n

theorem unique_path (L : Local q k) (hl : forward L) (w u : Pairs q k) :
    scanPairs L (k+1) w u = ∏ i, L i u (w i) := by
  have invariant (n : ℕ) (hn : n ≤ k+1) :
      suffixMatrix L n * scanPairs L n = suffixMatrix L 0 := by
    induction n with
    | zero => rw [scanPairs, Matrix.mul_one]
    | succ n ih =>
      have hn' : n < k+1 := hn
      rw [scanPairs, dif_pos hn', ← Matrix.mul_assoc,
        show suffixMatrix L (n+1) * localGate L ⟨n,hn'⟩ = suffixMatrix L n from
          suffix_step L hl ⟨n,hn'⟩]
      exact ih (by omega)
  have last : suffixMatrix L (k+1) = 1 := by
    ext x y
    have hc : (∀ i : Fin (k+1), i.val < k+1 → x i = y i) ↔ x = y :=
      ⟨fun h => funext (fun i => h i i.isLt), fun h _ _ => by rw [h]⟩
    have hempty : univ.filter (fun j : Fin (k+1) => k+1 ≤ j.val) = ∅ := by
      ext j; simp [not_le_of_gt j.isLt]
    simp only [suffixMatrix, Matrix.of_apply, hc, hempty, prod_empty, Matrix.one_apply]
  have hi := invariant (k+1) le_rfl
  rw [last, Matrix.one_mul] at hi
  simp [hi, suffixMatrix]

def oddLocal (q k : ℕ) (tested : Bool) : Local q k :=
  fun i u y =>
    if y.2 = (u i).2 ∧ (tested = false ∨ i = 0 ∨ high (u i).1 = high y.1) then
      wordCoupling q (high (u i).2) y.1 (u i).1
    else 0

def evenLocal (q k : ℕ) : Local q k :=
  fun i u y => if y.1 = (u i).1 then evenGate u i y.2 (u i).2 else 0

def bothLocal (q k : ℕ) : Local q k :=
  fun i u y =>
    wordCoupling q (high (u i).2) y.1 (u i).1 * evenGate u i y.2 (u i).2

private theorem next_unchanged (u : Pairs q k) (v : Pair q)
    (i j : Fin (k+1)) (h : i.val ≤ j.val) :
    evenGate (Function.update u i v) j = evenGate u j := by
  unfold evenGate
  split
  next hj =>
    have hn : (⟨j.val+1,hj⟩ : Fin (k+1)) ≠ i := by rw [Ne, Fin.ext_iff]; simp only; omega
    rw [Function.update_of_ne hn]
  · rfl

theorem odd_forward (q k : ℕ) (tested : Bool) : forward (oddLocal q k tested) := by
  intro i j h u v
  have hn : j ≠ i := by omega
  funext y
  simp only [oddLocal, Function.update_of_ne hn]

theorem even_forward (q k : ℕ) : forward (evenLocal q k) := by
  intro i j h u v
  have hn : j ≠ i := by omega
  funext y
  simp only [evenLocal, Function.update_of_ne hn, next_unchanged u v i j h.le]

theorem both_forward (q k : ℕ) : forward (bothLocal q k) := by
  intro i j h u v
  have hn : j ≠ i := by omega
  funext y
  simp only [bothLocal, Function.update_of_ne hn, next_unchanged u v i j h.le]

/-- Within one pair, the odd word changes first and the even word second. -/
theorem local_two_steps (q : ℕ) (i : Fin (k+1)) :
    localGate (evenLocal q k) i * localGate (oddLocal q k false) i =
      localGate (bothLocal q k) i := by
  ext w u
  let m := Function.update u i ((w i).1,(u i).2)
  rw [Matrix.mul_apply, sum_eq_single_of_mem m (mem_univ _)]
  · have eq : (∀ j, j ≠ i → w j = m j) ↔ (∀ j, j ≠ i → w j = u j) := by
      exact ⟨fun h j hj => by simpa [m, hj] using h j hj,
        fun h j hj => by simpa [m, hj] using h j hj⟩
    have hu : ∀ j, j ≠ i → m j = u j := fun j hj => Function.update_of_ne hj _ _
    have hi : m i = ((w i).1,(u i).2) := Function.update_self _ _ _
    have hg : evenGate m i = evenGate u i := next_unchanged _ _ _ _ le_rfl
    simp only [localGate, Matrix.of_apply, eq, if_pos hu, evenLocal, oddLocal, bothLocal,
      hi, hg, true_or, and_self, if_true]
    split <;> simp [mul_comm]
  · intro v _ hn
    simp only [localGate, Matrix.of_apply, evenLocal, oddLocal, true_or, and_true]
    split_ifs with h h₁ h' h₂ <;> try simp
    exfalso
    apply hn
    funext j
    by_cases hj : j = i
    · subst j
      simp only [m, Function.update_self]
      exact Prod.ext h₁.symm h₂
    simp [m, hj, h' j hj]

/-- Apply the couplings in order by alternating odd and even gates. -/
def alternating (q k : ℕ) : ℕ → Sq (Pairs q k)
  | 0 => 1
  | n+1 => if h : n < k+1 then
      localGate (evenLocal q k) ⟨n,h⟩ * localGate (oddLocal q k false) ⟨n,h⟩ *
        alternating q k n
    else alternating q k n

theorem alternating_eq (q k : ℕ) : alternating q k (k+1) = ordered q k := by
  have h (n : ℕ) : alternating q k n = scanPairs (bothLocal q k) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [alternating, scanPairs, ih]
      split
      · rw [local_two_steps]
      · rfl
  ext w u
  rw [h, unique_path _ (both_forward q k)]
  rfl

/-- Apply all tested odd gates and then all even gates. -/
def twoLayers (q k : ℕ) : Sq (Pairs q k) :=
  scanPairs (evenLocal q k) (k+1) * scanPairs (oddLocal q k true) (k+1)

theorem twoLayers_eq (q k : ℕ) : twoLayers q k = testedLayers q k := by
  ext w u
  let m : Pairs q k := fun i => ((w i).1,(u i).2)
  rw [twoLayers, Matrix.mul_apply, sum_eq_single_of_mem m (mem_univ _)]
  · rw [unique_path _ (even_forward q k), unique_path _ (odd_forward q k true),
      ← prod_mul_distrib, testedLayers, Matrix.of_apply]
    have hm (i : Fin (k+1)) : evenGate m i = evenGate w i := by
      unfold evenGate
      split <;> rfl
    refine prod_congr rfl fun i _ => ?_
    simp only [evenLocal, oddLocal, hm]
    simp [m, mul_ite, mul_comm]
  · intro v _ hn
    rw [unique_path _ (even_forward q k), unique_path _ (odd_forward q k true)]
    by_cases h : ∀ i, (w i).1 = (v i).1
    · have h' : ∃ i, (v i).2 ≠ (u i).2 := by
        by_contra! h'
        exact hn (funext fun i => Prod.ext (h i).symm (h' i))
      obtain ⟨i,hi⟩ := h'
      rw [prod_eq_zero (mem_univ i) (f := fun j => oddLocal q k true j u (v j))
        (by simp [oddLocal, hi]), mul_zero]
    · push Not at h
      obtain ⟨i,hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (f := fun j => evenLocal q k j v (w j))
        (by simp [evenLocal, hi]), zero_mul]

theorem circuit_overlap (q k : ℕ) (even : q/2 + q/2 = q)
    (U : Sq (Pairs q k)) (h : Uᴴ * U = 1) :
    ((U * alternating q k (k+1))ᴴ * (U * twoLayers q k)).trace / (2:ℂ)^(q*(2*(k+1))) =
      (1 - (loss q:ℂ))^k ∧
    0 ≤ loss q ∧ loss q ≤ 2 * (1 + Real.log ((2:ℝ)^q)) / 2^(q/2) := by
  rw [alternating_eq, twoLayers_eq]
  exact two_layer_overlap q k even U h

end UnitaryQFT
