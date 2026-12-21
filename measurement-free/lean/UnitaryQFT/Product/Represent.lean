import UnitaryQFT.Product.ModularAddress
import UnitaryQFT.Arithmetic.Karatsuba

/-! Appendix G.4. Compute the signed representatives as double-width
words. The extra factor on the second argument costs a shift and one
addition. We reject invalid shifts coherently and keep their contribution
to the normalization separate from the average over valid shifts. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Cyclic.Modular
variable {M p g : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def delta (t x : ZMod M) : ℤ := ((t+x).val : ℤ) - t.val

def sampleX (p : ℕ) (t x : Grid M I) : Grid (2^(2*p)) I :=
  fun i => (delta (t i) (x i) : Word (2*p))

def sampleY (p : ℕ) (u y : Grid M I) : Grid (2^(2*p)) I :=
  fun i => (2^p+1) * sampleX p u y i

def residual (p : ℕ) (H : Grid (2^(2*p)) I → Grid (2^(2*p)) I → ℂ)
    (x y : Grid M I) :=
  (∑ t : Grid M I, ∑ u : Grid M I,
    turn (- (∑ i, (delta (t i) (x i) : ℝ) * (delta (u i) (y i) : ℝ)) / (M * 2^(2*p))) *
      H (sampleX p t x) (sampleY p u y)) / (Fintype.card (Grid M I) : ℂ)^2

theorem delta_cost (hp : M+1 = 2^p) :
    Computes (fun z : Word p × Word p =>
      (delta (decode M z.1) (decode M z.2) : Word (2*p))) (1022*p+199) := by
  have ha := (add_cost hp).map (Projection.widen p (2*p))
  have hb := ((normalize_cost hp).pre (Projection.fst (B:=Word p))).map
    (Projection.widen p (2*p))
  have hc := (ha.pair hb).seq (difference_compute (2*p))
  convert hc using 1
  · funext z
    simp only [delta,Int.cast_sub,Int.cast_natCast,encode_val hp]
  · omega

theorem scale_cost (p : ℕ) :
    Computes (fun z : Word (2*p) => (2^p+1)*z) (addBudget (2*p)) := by
  simpa only [Arithmetic.Karatsuba.shift,add_mul,one_mul] using
    sum_words (Arithmetic.Karatsuba.shift_proj (show p ≤ 2*p by omega)) (Projection.self _)

def draw (M : ℕ) (z : W p I × W p I) (w : Grid M (I ⊕ I)) :
    W (2*p) I × W (2*p) I :=
  (sampleX p (w ∘ Sum.inl) (dec M z.1),sampleY p (w ∘ Sum.inr) (dec M z.2))

theorem draw_cost (hp : M+1 = 2^p) :
    Computes (fun z : (W p I × W p I) × W p (I ⊕ I) => draw M z.1 (dec M z.2))
      (Fintype.card I*(2406*p+402)) := by
  let A := (W p I × W p I) × W p (I ⊕ I)
  have pl (i : I) : Projection (fun z : A => (z.2 (.inl i), z.1.1 i)) := by
    rintro (j|j)
    · exact .inr ⟨Sum.inr (Sum.inl i,j),fun _ => rfl⟩
    · exact .inr ⟨Sum.inl (Sum.inl (i,j)),fun _ => rfl⟩
  have pr (i : I) : Projection (fun z : A => (z.2 (.inr i), z.1.2 i)) := by
    rintro (j|j)
    · exact .inr ⟨Sum.inr (Sum.inr i,j),fun _ => rfl⟩
    · exact .inr ⟨Sum.inl (Sum.inr (i,j)),fun _ => rfl⟩
  have preL (i : I) := (delta_cost hp).pre (pl i)
  have hL := Computes.assemble (f:=fun z : (W p I × W p I) × W p (I ⊕ I) =>
    fun i : I => (delta (decode M (z.2 (.inl i))) (decode M (z.1.1 i)) : Word (2*p))) (g:=1022*p+199)
    preL
  have preR (i : I) := ((delta_cost hp).seq (scale_cost p)).pre (pr i)
  have hR := Computes.assemble (f:=fun z : (W p I × W p I) × W p (I ⊕ I) =>
    fun i : I => (2^p+1) * (delta (decode M (z.2 (.inr i))) (decode M (z.1.2 i)) : Word (2*p))) (g:=1022*p+199+addBudget (2*p))
    preR
  rw [show Fintype.card I*(2406*p+402) = Fintype.card I*(1022*p+199)+Fintype.card I*(1022*p+199+addBudget (2*p)) by unfold addBudget; ring]
  exact hL.pair hR

end UnitaryQFT.Product.Represent
