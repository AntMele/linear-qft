import UnitaryQFT.Product.Residues
import UnitaryQFT.Product.Substitute
import UnitaryQFT.Product.Chunks

/-! Composition of the cyclic tests, the core and the small correction.
All checks involve finite sums, matrices or circuits of specified size.
The two tail estimates concern one input at a time. Neither estimate
assumes the result of performing the cyclic tests. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts

/-- At width n, use i word pairs and j seed words, each p bits long.
The cyclic modulus is m+1. The gate budget G also bounds workspace. -/
structure Trial (n l G : ℕ) where
  m : ℕ
  p : ℕ
  i : ℕ
  j : ℕ
  modulus : m+1+1 = 2^p
  sparseRejections : 4*j ≤ 2^p
  P : Matrix (Fin i) (Fin j) (ZMod (m+1))
  Q : Matrix (Fin i) (Fin j) (ZMod (m+1))
  x : Shift n → Grid (m+1) (Fin i)
  y : Shift n → Grid (m+1) (Fin i)
  cross : Pᵀ * Q = 0
  left : ∀ t, Qᵀ *ᵥ x t = 0
  right : ∀ t, Pᵀ *ᵥ y t = 0
  S : Finset (Grid (m+1) (Fin i))
  T : Finset (Grid (m+1) (Fin i))
  tests : ∀ t, screens P Q S T (x t) (y t)
  R : Grid (m+1) (Fin i) → Grid (m+1) (Fin i) → ℂ
  small : ∀ x y, ‖R x y‖ ≤ 1
  near : ∀ x y, ‖R x y - 1‖ ≤ 1/4
  ε : ℝ
  η : ℝ
  xTail : ∀ y, tail S (fun a => R a y) ≤ ε
  yTail : ∀ x, tail T (R x) ≤ η
  b : ℕ
  f : Grid (m+1) (Fin i) → Grid (m+1) (Fin i) → Word b
  e : Word (p*j) ≃ (Fin j → Word p)
  c : ℕ
  arithmetic : Computes (address (residues (m+1) e) (substituted P Q x y f)) c
  g : ℕ
  U : Sq (Word b)
  core : Compiles U g
  d : ℝ
  coreError : ∀ x y, ‖U (f x y) (f x y) - wave x y * R x y‖ ≤ d
  h : ℕ
  C : Sq (Shift n)
  correct : Compiles C h
  a : ℝ
  correctionError : ∀ t, ‖C t t * wave (x t) (y t) - χ (t.1*t.2)‖ ≤ a
  size : h + averageCost g c b (p*j) ≤ G
  accuracy : a + d + 2*(ε+S.card*η) ≤ 1/(2:ℝ)^l

variable {n l G k g : ℕ}

theorem Trial.compile (q : Trial n l G) :
    ∃ z : ℂ, 1/2 ≤ ‖z‖ ∧ ∃ U : Sq (Shift n), Compiles U G ∧
      ∀ t, ‖U t t - z * χ (t.1*t.2)‖ ≤ 1 / (2:ℝ)^l := by
  have hp := residues_sum q.e (Nat.le_of_succ_le q.modulus.le)
  have hc := q.correct.mul (sampler q.core hp q.arithmetic)
  rw [width_word] at hc
  refine ⟨mix q.P q.Q q.R 0 0 / 2^(q.p*q.j),?_,_,hc.mono q.size,?_⟩
  · exact scalar_lower _ (fun _ => q.near _ _)
      (residues_mass q.modulus (by simpa using q.sparseRejections) (by simp))
  intro t
  rw [Matrix.mul_diagonal]
  exact average_error t (entry_le q.correct t) q.cross (q.right t) (q.left t) (q.tests t)
    q.small q.xTail q.yTail q.coreError (q.correctionError t) (valid_upper hp)
    (by positivity) q.accuracy

theorem cyclic_suffices (h : ∀ n l, k*(l+1) ≤ n → 1 ≤ n → Nonempty (Trial n l (g*n))) :
    ProductPhaseBound (factor k g) := by
  apply Raw.suffices
  intro n l hn hn'
  obtain ⟨q⟩ := h n l hn hn'
  exact q.compile

/-- Construction from a checked transformation. The correction need
only match the logical product on K, before any of the cyclic shears.
The change of variables, phase preservation and all tests on the
physical arrays then follow from the checked transformation. -/
def Check.trial {K : Type} [Fintype K] [DecidableEq K] {m i j p b c h : ℕ}
    (F : Check (m+1) (Fin i) K (Fin j)) (hp : m+1+1 = 2^p) (hj : 4*j ≤ 2^p)
    (x y : Shift n → Grid (m+1) K)
    {w : Grid (m+1) (Fin i) → Grid (m+1) (Fin i) → ℕ} {t : ℕ}
    (checks : F.kills w t)
    {S T : Finset (Grid (m+1) (Fin i))} (weights : ∀ u ∈ S, ∀ v ∈ T, w u v ≤ t)
    (R : Grid (m+1) (Fin i) → Grid (m+1) (Fin i) → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (hr : ∀ x y, ‖R x y - 1‖ ≤ 1/4)
    {ε η a d : ℝ} (hS : ∀ y, tail S (fun a => R a y) ≤ ε) (hT : ∀ x, tail T (R x) ≤ η)
    (f : Grid (m+1) (Fin i) → Grid (m+1) (Fin i) → Word b)
    (e : Word (p*j) ≃ (Fin j → Word p))
    (arith : Computes (address (residues (m+1) e) (substituted F.Aᵀ F.Bᵀ
      (fun z => F.Uᵀ *ᵥ x z) (fun z => F.Vᵀ *ᵥ y z) f)) c)
    {U : Sq (Word b)} (hu : Compiles U g)
    (hcore : ∀ x y, ‖U (f x y) (f x y) - wave x y * R x y‖ ≤ d)
    {C : Sq (Shift n)} (hc : Compiles C h)
    (hd : ∀ z, ‖C z z * wave (x z) (y z) - χ (z.1*z.2)‖ ≤ a)
    (size : h + averageCost g c b (p*j) ≤ G)
    (accuracy : a + d + 2*(ε+S.card*η) ≤ 1/(2:ℝ)^l) : Trial n l G where
  m := m
  p := p
  i := i
  j := j
  modulus := hp
  sparseRejections := hj
  P := F.Aᵀ
  Q := F.Bᵀ
  x := fun z => F.Uᵀ *ᵥ x z
  y := fun z => F.Vᵀ *ᵥ y z
  cross := (F.axes checks weights 0 0).1
  left z := (F.axes checks weights (x z) (y z)).2.1
  right z := (F.axes checks weights (x z) (y z)).2.2.1
  S := S
  T := T
  tests z := (F.axes checks weights (x z) (y z)).2.2.2.1
  R := R
  small := hR
  near := hr
  ε := ε
  η := η
  xTail := hS
  yTail := hT
  b := b
  f := f
  e := e
  c := c
  arithmetic := arith
  g := g
  U := U
  core := hu
  d := d
  coreError := hcore
  h := h
  C := C
  correct := hc
  a := a
  correctionError z := by rw [F.product]; exact hd z
  size := size
  accuracy := accuracy

end UnitaryQFT.Product
