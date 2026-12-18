import LinearQFT.Decoder.Padding

/-!
Interface to the lossless expander construction used in Appendix C.
The input is a family of bipartite graphs, before the four-copy construction.
It supplies neither a decoder nor a recovery theorem. The latter are proved
here. Costs of obtaining neighbor lists are tracked separately.
-/

noncomputable section
namespace LinearQFT.Decoder
open Resource

/-- A check matrix with exactly h rows for 4h labels. -/
structure Code (h : ℕ) where
  graph : Graph (4*h) h
  d : ℕ
  D : ℕ
  τ : ℝ
  pos : 0 < d
  tau_pos : 0 < τ
  tau_lt : τ < 1
  regular : graph.Regular d
  bounded : graph.Bounded D
  expand : graph.Expands d ((d+1:ℝ) * (τ * (4*h : ℕ)))

namespace Code
variable {h p : ℕ}

def dec (C : Code h) (s : Fin h → Word p) : Fin (4*h) → Word p :=
  C.graph.decode C.d C.D s

/-- Recovery holds at the inclusive threshold of Lemma IV.3. -/
theorem recover (C : Code h) {z : Fin (4*h) → Word p}
    (hs : ∀ k : Fin p, ((layer z k).card : ℝ) ≤ C.τ * (4*h : ℕ)) :
    C.dec (C.graph.sums z) = z := by
  apply Graph.decode_correct C.pos C.regular C.bounded C.expand
  intro k
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul_of_nonneg_left (hs k) (by positivity)

theorem recover_sparse (C : Code h) {z : Fin (4*h) → Word p}
    (hs : sparse (C.τ/2) z) : C.dec (C.graph.sums z) = z := by
  refine C.recover fun k => (hs k).le.trans ?_
  exact mul_le_mul_of_nonneg_right (half_le_self C.tau_pos.le) (by positivity)

theorem worst_case (C : Code h) (r : Mask h) :
    let t := C.graph.result C.d C.D r
    t.flips ≤ h ∧ t.visits ≤ (4 + (C.d*C.D+1))*h := by
  have H := C.graph.binary_worst_case C.regular C.bounded r
  simpa only [add_mul (4:ℕ), budget] using H.2.2.2

end Code

/-- Combinatorial input from Golowich, Theorem 2 and Section 3.1, with
bounded size ratios in the O'Donnell–Pratt instantiation. The unused lower
size ratio and the strong explicitness costs are unnecessary for recovery.
Indexing starts at the first positive size used. -/
structure Family where
  d : ℕ
  D : ℕ
  μ : ℝ
  size : ℕ → ℕ
  checks : ℕ → ℕ
  G : ∀ i, Graph (size i) (checks i)
  ratio : ℕ
  pos : 0 < d
  mu_pos : 0 < μ
  mu_le : μ ≤ 1
  first : 0 < size 0
  growing : ∀ i, size i < size (i+1)
  gap : ∀ i, size (i+1) ≤ ratio * size i
  room : ∀ i, 4 * checks i ≤ size i
  regular : ∀ i, (G i).Regular d
  bounded : ∀ i, (G i).Bounded D
  expand : ∀ i, (G i).Expands d (μ * size i)

namespace Family

def tau (A : Family) : ℝ := A.μ / (4 * (A.d+1:ℝ))

theorem tau_pos (A : Family) : 0 < A.tau :=
  div_pos A.mu_pos (by positivity)

theorem tau_lt (A : Family) : A.tau < 1 := by
  rw [tau, div_lt_iff₀ (by positivity)]
  linarith [A.mu_le, Nat.cast_nonneg (α := ℝ) A.d]

theorem radius (A : Family) (i : ℕ) :
    (A.d+1:ℝ) * (A.tau * (4*A.size i : ℕ)) = A.μ * A.size i := by
  unfold tau
  push_cast
  field_simp

def code (A : Family) (i : ℕ) : Code (A.size i) where
  graph := (A.G i).four (A.room i)
  d := A.d
  D := A.D
  τ := A.tau
  pos := A.pos
  tau_pos := A.tau_pos
  tau_lt := A.tau_lt
  regular := Graph.four_regular _ (A.regular i)
  bounded := Graph.four_bounded _ (A.bounded i)
  expand := by
    rw [A.radius]
    exact Graph.four_expands _ (A.expand i)

def batch (A : Family) (i : ℕ) := 4*A.size i

theorem size_gt (A : Family) (i : ℕ) : i < A.size i := by
  induction i with
  | zero => exact A.first
  | succ i ih => exact Nat.lt_of_le_of_lt ih (A.growing _)

theorem unbounded (A : Family) (t : ℕ) : ∃ i, t ≤ A.batch i := by
  refine ⟨t, ?_⟩
  have := A.size_gt t
  unfold batch
  omega

theorem batch_ratio (A : Family) (i : ℕ) : A.batch (i+1) ≤ A.ratio * A.batch i := by
  rw [batch, batch, mul_left_comm A.ratio]
  exact Nat.mul_le_mul_left _ (A.gap i)

/-- First admissible size at or above the requested threshold. -/
def pick (A : Family) (t : ℕ) := Nat.find (A.unbounded t)

theorem pick_lower (A : Family) (t : ℕ) : t ≤ A.batch (A.pick t) :=
  Nat.find_spec (A.unbounded t)

theorem pick_upper (A : Family) (t : ℕ) :
    A.batch (A.pick t) ≤ A.batch 0 + A.ratio * t := by
  cases h : A.pick t with
  | zero => omega
  | succ i =>
    have hh : i < A.pick t := by omega
    have hu : A.batch i < t := Nat.lt_of_not_ge (Nat.find_min (A.unbounded t) hh)
    exact (A.batch_ratio _).trans ((Nat.mul_le_mul_left _ hu.le).trans (Nat.le_add_left _ _))

end Family
end LinearQFT.Decoder
