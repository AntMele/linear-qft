import UnitaryQFT.Encoding.ExpandCircuit

/-! A finite realization using the three-group sampler. The count
below includes an exponential table for the two selection operations.
The preceding theorem sparse_circuit accepts sharper gate bounds. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 65536
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3000000

variable {I R O K B : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Nonempty R] [Fintype O] [DecidableEq O] [Fintype K] [DecidableEq K]
    [Reg B] [Fintype B] [DecidableEq B] {s t k b g d : ℕ} {η : ℝ}

theorem sparse_grouped_table
    {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
    (hg : Both (encoder G H) b) (he : Both E b)
    {A : Matrix O (Group R) ℤ} (ha : Both A g) (hd : Distance η A)
    (hl : Fintype.card O ≤ d * Fintype.card (Group R)) (hk : 0 < k)
    (hw : ((Nat.clog 2 s + ceilGroups (length (Groups R) (Groups R) K) k +
      4*k*t+2) * (2*d) : ℕ) ≤ η * Fintype.card (Group R)) (hd' : 0 < d)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1)
    {U : Sq (Outputs I (Groups R) K s × B)} {u v : ℕ} (hU : Gates 3 U u v)
    (hu : ∀ y, zeroBlock (init (Outputs I (Groups R) K s) (zeros B)) U y y = localProduct f y) :
    let m := Fintype.card (Groups R)
    let o := Fintype.card (ThreeRows O)
    let g' := 3*(Fintype.card (Group R)+g)+2*m
    let D := randomCost s b g' o (Fintype.card I) m o (Fintype.card K)
    let w := sparseBits (Groups R) (ThreeRows O) K s k m
    let l := listCost w (width (Payload (Groups R) (ThreeRows O) K s))
    ∃ W, Gates 3 W (3*l+2*w+(D+u+D)) (max w (max D v)) ∧
      zeroBlock (sparseInit I (Groups R) (ThreeRows O) K s k m B) W =
        batch t G H (randomMap (allGroups A) (repeatRows (repeatNext (cyclic R O)))) E
          (occupied A) f := by
  intro m o g' D w l
  obtain ⟨change,hp⟩ := pivot_mean_exists (occupied_toggle A)
  have hc : ∀ S : Finset (Groups R), S ≠ ∅ → S.card ≤ t →
      Nat.clog 2 s + ceilGroups (length (Groups R) (Groups R) K) k + 4*k*t+2 ≤
        (occupied A S).card ∧ (occupied A S).card ≤ m := by
    intro S hS _
    refine ⟨?_,card_le_univ _⟩
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2*d)
    exact_mod_cast hw.trans (occupied_size hd hl hS)
  let e := layout (Groups R) (Groups R) K hk
  let q := selectTerm e s t m (occupied A) (payload (a := Nat.clog 2 s) E change s)
  let Y := Payload (Groups R) (ThreeRows O) K s
  let W := LocalWork I (Groups R) K s B
  have hx := word_table (fun i => route_gates (X := Input I s) (B := W) (q i))
  have hy := word_table (fun i => (flag_gates (q i)).right ((Input I s × Y) × W))
  exact sparse_circuit hp hg he (allGroups_cost ha) (repeat_both _) hk hc hf hU hu
    (hx.mono (le_max_left _ _) (Nat.zero_add _).le) (hy.mono (le_max_right _ _) (Nat.zero_add _).le)

open scoped Matrix.Norms.L2Operator

/-- The diagonal of the expanded sampler has the desired error, with
no hypothesis about conditional distributions or independent pivots. -/
theorem grouped_mean_error {α : ℝ} {c : ℕ} {G H : Matrix (Groups R) I ℤ}
    {E : Matrix K (Groups R) ℤ} (h : Codes α c G H E)
    (A : Matrix O (Group R) ℤ) (hb : 0 < b) (hsize : (c:ℝ) ≤ b * α) (hs : s ≤ b)
    (f : Pair s → ℂ) (hzero : ∀ y, f (0, y) = 1) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : ∀ x, ‖f x - 1‖ ≤ 1 / (2:ℝ)^(16*b)) :
    let t := cutoff α (Fintype.card I)
    let T := repeatRows (repeatNext (cyclic R O))
    ∃ change,
      ‖diagonal (signedMean s t (occupied A) (payload (a := Nat.clog 2 s) E change s)
         (sample G H (allGroups A) T E (localGate f))) -
        ((3/4:ℂ) * coefficient f 0 ^ Fintype.card (I ⊕ Groups R)) •
          diagonal (ideal : Input I s → ℂ)‖ ≤ 1 / 2^(b*(t+1)) := by
  intro t T
  have hz : ∀ y, localGate f (0,y) = 1 := by simp [localGate,hzero]
  obtain ⟨change,he⟩ := grouped_batch_eq A G H E t (localGate f) hz
  have hd : diagonal (signedMean s t (occupied A) (payload (a := Nat.clog 2 s) E change s)
      (sample G H (allGroups A) T E (localGate f))) =
      batch t G H (randomMap (allGroups A) T) E (occupied A) (localGate f) := by
    ext x y
    rw [diagonal_apply,he]
    simp [batch,diagonal_apply,T]
  refine ⟨change,?_⟩
  rw [hd]
  exact h.error _ _ (occupied_lower A) hb hsize hs f hzero hf hδ

end UnitaryQFT.Encoding.Sparse
