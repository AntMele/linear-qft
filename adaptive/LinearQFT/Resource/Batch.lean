import LinearQFT.Resource.Transition
import LinearQFT.Probability.Chernoff

/-!
The joint law of the two error labels is the law derived by twirling.
Take independent copies of that *joint* law, then union bound over the
2p layers. The two sides and all positions within a copy may be correlated.
-/

noncomputable section
namespace LinearQFT.Resource
open Finset
open scoped Classical

abbrev Batch (p m : ℕ) := Fin m → Label p

def rawLaw (p w : ℕ) : Law (Label p) where
  mass := weights (raw p w)
  nonneg := weight_nonneg _
  total := weights_sum (raw_norm p w)

def batchLaw (p w m : ℕ) : Law (Batch p m) := (rawLaw p w).iid (Fin m)

variable {p w m : ℕ} {t : ℝ}

def layer (z : Fin m → Word p) (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => transition (z i) k = true)

def sparse (t : ℝ) (z : Fin m → Word p) : Prop :=
  ∀ k : Fin p, ((layer z k).card : ℝ) < t*m

def good (t : ℝ) (x : Batch p m) : Prop :=
  ∀ s : Side, sparse t (fun i => s.get (x i))

theorem layer_card (z : Fin m → Word p) (k : ℕ) :
    ((layer z k).card : ℝ) =
    ∑ i, if transition (z i) k then (1:ℝ) else 0 := by
  rw [← sum_filter]
  simp [layer]

theorem single_transition (p w : ℕ) (s : Side) (k : Fin p) :
    (rawLaw p w).prob (fun l => transition (s.get l) k = true) ≤ alpha w := by
  simpa only [Law.prob, rawLaw] using transition_bound p w s k.isLt

theorem transition_tail (m : ℕ) (s : Side) (k : Fin p)
    (ht : alpha w < t) (h1 : t < 1) :
    (batchLaw p w m).prob (fun x =>
      t*m ≤ ((layer (fun i => s.get (x i)) k).card : ℝ)) ≤
      Real.exp (-(m * relEntropy t (alpha w))) := by
  simp only [layer_card, batchLaw]
  have H := (rawLaw p w).chernoff (fun l => transition (s.get l) k = true) m
    (single_transition p w s k) (alpha_pos w) ht h1
  refine le_trans (Law.prob_mono _ ?_) H
  intro x hx
  refine le_trans hx (sum_le_sum ?_)
  intro i _
  by_cases h : transition (s.get (x i)) k = true <;> simp [h]

theorem side_bad (m : ℕ) (s : Side) (ht : alpha w < t) (h1 : t < 1) :
    (batchLaw p w m).prob (fun x => ¬ sparse t (fun i => s.get (x i))) ≤
      p * Real.exp (-(m * relEntropy t (alpha w))) := by
  let E := fun (k : Fin p) (x : Batch p m) =>
    t*m ≤ ((layer (fun i => s.get (x i)) k).card : ℝ)
  refine (Law.prob_mono _ (F := fun x => ∃ k, E k x) ?_).trans ?_
  · intro x hx
    simpa [sparse, E] using hx
  · refine (Law.union _ E).trans ((sum_le_sum
      (fun k _ => transition_tail m s k ht h1)).trans ?_)
    simp

theorem bad_probability (p w m : ℕ) (ht : alpha w < t) (h1 : t < 1) :
    (batchLaw p w m).prob (fun x => ¬ good t x) ≤
      2 * p * Real.exp (-(m * relEntropy t (alpha w))) := by
  let E := fun (s : Side) (x : Batch p m) => ¬ sparse t (fun i => s.get (x i))
  refine (Law.prob_mono _ (F := fun x => E .u x ∨ E .v x) ?_).trans ?_
  · intro x hx
    by_contra h
    apply hx
    intro s
    cases s
    · exact Classical.byContradiction fun hf => h (.inl hf)
    · exact Classical.byContradiction fun hf => h (.inr hf)
  · refine ((batchLaw p w m).union_two (E .u) (E .v)).trans
      ((add_le_add (side_bad (p := p) m .u ht h1) (side_bad (p := p) m .v ht h1)).trans ?_)
    apply le_of_eq
    ring

end LinearQFT.Resource
