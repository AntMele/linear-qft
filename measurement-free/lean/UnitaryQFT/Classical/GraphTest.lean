import UnitaryQFT.Product.DyadicLift
import UnitaryQFT.Product.Rayleigh

/-! Direct search for the five lifted graphs of Appendix H at seed width.
We test the mixing inequality on the lifted rectangles themselves. This
avoids any numerical spectral computation. The search is exponential in
the number of lifted vertices, which fits the seed budget. -/
namespace UnitaryQFT.Preprocessing.Graph
open Product.Cyclic Finset

abbrev Config (p b n : ℕ) :=
  (Ports b → Equiv.Perm (Fin n)) × (Ports b → Fin n → ZMod p)

variable {n p b g : ℕ} [NeZero p] {C : Type}

def strip (G : Net p b (Fin n) C) : Config p b n := (G.src,G.shift)

def net (X : Config p b n) (C : Type) : Net p b (Fin n) C where
  src := X.1
  shift := X.2
  alpha _ _ := ∅
  beta _ _ := ∅

abbrev Subset (p n : ℕ) := Finset (Fin n × ZMod p)

def count (X : Config p b n) (i : Fin 5) (U V : Subset p n) :=
  ∑ v ∈ V, ∑ j : Fin (degree b i), if (net X Unit).lift ⟨i,j⟩ v ∈ U then 1 else 0

omit [NeZero p] in
theorem count_strip (G : Net p b (Fin n) C) (i : Fin 5) (U V : Subset p n) :
    count (strip G) i U V = G.edges i U V := by
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro j _
  by_cases h : G.lift ⟨i,j⟩ v ∈ U
  · rw [if_pos h]; exact if_pos h
  · rw [if_neg h]; exact if_neg h

/-- Truncated subtraction implements the one-sided test. When the edge
count is below its mean there is no constraint to check. -/
def passes (e a N g : ℕ) : Bool :=
  decide ((e*N-a)^2 ≤ (g*N)^2*a)

theorem passes_iff (e a N g : ℕ) (hN : 0 < N) : passes e a N g = true ↔
    (e:ℝ) ≤ a/N+g*Real.sqrt a := by
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  rw [passes,decide_eq_true_eq]
  rcases le_total (e*N) a with h|h
  · rw [Nat.sub_eq_zero_of_le h,zero_pow (by decide : 2 ≠ 0)]
    exact iff_of_true (Nat.zero_le _) ((le_div_iff₀ hn).mpr
      (by exact_mod_cast h : (e:ℝ)*N ≤ a) |>.trans (le_add_of_nonneg_right (by positivity)))
  have ht : (a:ℝ) ≤ (e:ℝ)*N := by exact_mod_cast h
  have h₀ : (e*N-a)^2 ≤ (g*N)^2*a ↔
      ((e:ℝ)*N-a)^2 ≤ ((g:ℝ)*N)^2*a := by
    rw [← Nat.cast_mul,← Nat.cast_sub h]
    exact_mod_cast Iff.rfl
  rw [h₀]
  have he : ((g:ℝ)*N)^2*a = ((g:ℝ)*N*Real.sqrt a)^2 := by
    rw [mul_pow _ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  rw [he,sq_le_sq₀ (sub_nonneg.mpr ht) (by positivity),←sub_le_iff_le_add,
    le_div_iff₀ hn]
  constructor <;> intro h' <;> linarith

def rectangle (g : ℕ) (X : Config p b n) (i : Fin 5) (U V : Subset p n) : Bool :=
  passes (count X i U V) (degree b i * U.card * V.card) (n*p) g

def test (g : ℕ) (X : Config p b n) : Bool :=
  decide (∀ i U V, rectangle g X i U V = true)

theorem test_strip (hn : 0 < n) (G : Net p b (Fin n) C) :
    test g (strip G) = true ↔ G.Mix g := by
  have hp := NeZero.pos p
  simp only [test,decide_eq_true_eq,rectangle,passes_iff _ _ _ _ (Nat.mul_pos hn hp),
    count_strip,Net.Mix,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul]

theorem test_iff (hn : 0 < n) (X : Config p b n) (C : Type) :
    test g X = true ↔ (net X C).Mix g := test_strip hn (net X C)

end UnitaryQFT.Preprocessing.Graph
