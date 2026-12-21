import UnitaryQFT.Circuit.Plan

/-! Lemma III.1. Cancel the second transform in a pair before attaching
the next pair. The two-block case handles a short last block directly. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Blocks
open LinearQFT.Circuit
open scoped Matrix.Norms.L2Operator

def calls (L : ℕ) := max 1 (2 * L - 3)

theorem retained_join {a b q : ℕ} (j : Word a) (y : Word b) (r : Word q) :
    retained b j (joinEquiv b q (y,r)) = full j y := by
  have hr : r.val < 2 ^ q := ZMod.val_lt r
  simp only [retained, full, top_val, join_apply, join_val, Nat.add_sub_cancel_left,
    min_eq_left (Nat.le_add_right b q)]
  rw [Nat.mul_comm y.val, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hr, add_zero]

def pairQFT (b : ℕ) : Sq (Word b × Word b) :=
  (qft (b+b)).submatrix (packOut b b) (joinEquiv b b)

theorem cancel_pair (b : ℕ) :
    onRight (Word b) (qft b)ᴴ * pairQFT b =
      diagonal (Function.uncurry (@full b b)) * onLeft (qft b) (Word b) := by
  have hp : pairQFT b = splitOp (qft b) full (qft b) := by
    ext ⟨i,u⟩ ⟨j,v⟩
    rw [pairQFT, submatrix_apply, exact_step b b, step_apply, splitOp_apply]
  have ha : onRight (Word b) (qft b)ᴴ = (onRight (Word b) (qft b))ᴴ := by
    ext ⟨i,u⟩ ⟨j,v⟩
    simp [onRight_apply, conjTranspose_apply, apply_ite (starRingEnd ℂ), eq_comm]
  rw [hp, splitOp, ha, ← Matrix.mul_assoc,
    ((qft_iso b).onRight (Word b)).gram, Matrix.one_mul]

def groupPair (b q : ℕ) : Word b × Word (b+q) ≃ (Word b × Word b) × Word q :=
  ((Equiv.refl _).prodCongr (joinEquiv b q).symm).trans (Equiv.prodAssoc _ _ _).symm

theorem groupPair_wiring (b q : ℕ) : Wiring (groupPair b q) :=
  ((Wiring.refl _).prod (Wiring.join _ _).symm).trans (Wiring.assoc _ _ _).symm

/-- The suffix of length q does not participate in this pair. -/
theorem first_pair (b q : ℕ) :
    (onLeft (onRight (Word b) (qft b)ᴴ * pairQFT b) (Word q)).submatrix
      (groupPair b q) (groupPair b q) =
      diagonal (Function.uncurry (@retained b (b+q) b)) * onLeft (qft b) (Word (b+q)) := by
  rw [cancel_pair]
  ext ⟨i,u⟩ ⟨j,v⟩
  obtain ⟨⟨a,r⟩,rfl⟩ := (joinEquiv b q).surjective u
  obtain ⟨⟨c,s⟩,rfl⟩ := (joinEquiv b q).surjective v
  have hg (x y : Word b) (z : Word q) :
      groupPair b q (x, joinEquiv b q (y,z)) = ((x,y),z) := by
    change ((Equiv.prodAssoc _ _ _).symm (x, (joinEquiv b q).symm (joinEquiv b q (y,z)))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  simp only [submatrix_apply, hg,
    onLeft_apply, diagonal_mul, Function.uncurry_apply_pair, retained_join,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

variable {b n L : ℕ} {E : Type} [Fintype E]

theorem overlapping (s : Layout b n L) (f : ∀ a : ℕ, Sq (Word a × E)) :
    ∃ W, Plan (2*b) f s.approx W (calls L) := by
  induction s with
  | last _ ha => exact ⟨_, .call _ (by omega)⟩
  | @more q l hb t ih =>
    cases t with
    | last _ hq =>
      have he : (@retained b q b) = full := funext fun _ => funext (retained_short hq _)
      rw [Layout.approx, Layout.approx, he, ← exact_step]
      exact ⟨_, .call _ (by omega)⟩
    | @more r k h t =>
      obtain ⟨_,ht⟩ := ih
      have hp : ∃ W, Plan (2*b) f (pairQFT b) W 1 :=
        ⟨_, .wire (.out _ _) (.join _ _) (.call _ (by omega))⟩
      obtain ⟨_,hp⟩ := hp
      have hi := Plan.right (Word b) (Plan.backward (P := 2*b) (f := f) b (by omega))
      obtain ⟨_,hl⟩ := (hp.seq hi).left (Word r)
      have hfirst := Plan.wire (groupPair_wiring b r) (groupPair_wiring b r) hl
      rw [first_pair] at hfirst
      have hfinal := Plan.wire (Wiring.out b (b+r)).symm (Wiring.join b (b+r)).symm
        (hfirst.seq (ht.right (Word b)))
      have hk := t.dimensions.1
      rw [show calls (k+1+1) = 1+1+calls (k+1) by unfold calls; omega]
      exact ⟨_, hfinal⟩

theorem overlapping_error (s : Layout b n L) :
    ‖s.approx - qft n‖ ≤ truncError b L :=
  (operator_error_iff _ _ (truncError_nonneg _ _)).mp s.error

end UnitaryQFT
