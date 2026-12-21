import UnitaryQFT.Product.SecondAxisAverage

/-! Appendix G.3. Replace z by z′−y before estimating the tail.
For fixed z′, the check words are independent of the second input y. -/
noncomputable section
namespace UnitaryQFT.Product.SecondAxis
open LinearQFT Finset Seed Residual
open scoped Classical ComplexConjugate
variable {k C m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

variable (F : Seed.Family k C R)
    (a : Grid (2^m) (Fin k) → Grid (2^m) (Fin k) → Fin m → (Fin k ⊕ R) → ℝ)
    (b : Grid (2^m) (Fin k) → Planes R m → ℂ)

def raw (z y : G) (s : P) (x : G) (r : P) :=
  b z r * F.twist (a z y) (Mask.maskEquiv (Mask.translate F)) x r s

def branch (z t x : G) (s r q : P) (y : G) :=
  raw F a b (z-y) y s (t+x) r * conj (raw F a b (z-y) y s t q)

def model (L : ℝ) (z y : G) :=
  Transfer.perturbed F (a z y) L (b z)

theorem shifted_mean (L : ℝ) (x y : G) :
    Represent.mixed (model F a b L) x y =
      avg (fun z => ∑ s ∈ Mask.transcripts F m L,
        avg (fun t => avg (fun r => avg (fun q => branch F a b z t x s r q y)))) := by
  let f := model F a b L
  have he (z : G) : shared (f (z-y) y) x =
      ∑ s ∈ Mask.transcripts F m L, avg (fun t =>
        avg (fun r => avg (fun q => branch F a b z t x s r q y))) := by
    unfold shared
    have hs : ∑ s ∈ Mask.transcripts F m L, ac (f (z-y) y s) x =
        ∑ s, ac (f (z-y) y s) x := by
      refine sum_subset (subset_univ _) ?_
      intro s _ h
      simp only [Mask.transcripts,mem_filter,mem_univ,true_and] at h
      simp [ac,f,model,Transfer.perturbed,h]
    rw [← hs]
    refine sum_congr rfl fun s h => ?_
    have ht := (mem_filter.mp h).2
    have hF (t : G) : f (z-y) y s t = avg (raw F a b (z-y) y s t) := by
      unfold f
      rw [model,Transfer.perturbed,if_pos ht]
      rfl
    change avg (fun t => f (z-y) y s (t+x)*conj (f (z-y) y s t)) = _
    simp_rw [hF,avg_mul_conj]
    rfl
  change avg (fun z => shared (f z y) x) = _
  simp_rw [← he]
  exact congrArg (fun w : ℂ => w / Fintype.card G)
    (Equiv.sum_comp (Equiv.subRight y) (fun z => shared (f z y) x)).symm

theorem mixed_energy (L : ℝ) (x : G) (T : Finset G)
    {e : ℝ} (h : ∀ z t s r q, energy T (branch F a b z t x s r q) ≤ e) :
    energy T (Represent.mixed (model F a b L) x) ≤
      ((Mask.transcripts F m L).card:ℝ)^2*e := by
  rw [show Represent.mixed (model F a b L) x = _ from funext (shifted_mean F a b L x)]
  refine avg_energy T (fun z y => ∑ s ∈ Mask.transcripts F m L,
    avg (fun t => avg (fun r => avg (fun q => branch F a b z t x s r q y)))) ?_
  intro z
  refine finite_energy T _ (fun s y =>
    avg (fun t => avg (fun r => avg (fun q => branch F a b z t x s r q y)))) ?_
  intro s _
  refine avg_energy T (fun t y => avg (fun r => avg (fun q => branch F a b z t x s r q y))) ?_
  intro t
  refine avg_energy T (fun r y => avg (fun q => branch F a b z t x s r q y)) ?_
  exact fun r => avg_energy T (fun q => branch F a b z t x s r q) (h z t s r)

end UnitaryQFT.Product.SecondAxis
