import UnitaryQFT.Product.PartialSample
import UnitaryQFT.Product.AxisTransform

/-! Independent cyclic shifts on arbitrary edges, with simultaneous
control of the real and imaginary parts on every rectangle and for
every nontrivial character. This is the existence part of Appendix H.
The proof uses the unrounded characters throughout. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Real
open scoped Classical
variable {p N : ℕ} [NeZero p] {X I : Type} [Fintype I] [Fintype X]

omit [NeZero p] in
private theorem budget (hN : 0 < N) (hp : p ≤ 2^N) :
    ((2^N * 2^N * p * (2*2) : ℕ):ℝ) < exp (4*N) := by
  calc
    _ ≤ (↑((2:ℕ)^(5*N)) : ℝ) := by
      exact_mod_cast (show 2^N * 2^N * p * (2*2) ≤ 2^(5*N) by
        apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp))
        rw [← pow_add,← pow_add,show 2*2 = (2:ℕ)^2 by decide,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega))
    _ < _ := by
      rw [Nat.cast_pow,Nat.cast_ofNat,pow_mul,mul_comm,Real.exp_nat_mul]
      apply pow_lt_pow_left₀ _ (by norm_num) hN.ne'
      rw [show (4:ℝ) = (4:ℕ)*1 by norm_num,Real.exp_nat_mul]
      exact lt_of_le_of_lt (by norm_num : (2:ℝ)^5 ≤ (2.5:ℝ)^4)
        (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))

private abbrev Rectangle (I : Type) (p : ℕ) :=
  Finset I × Finset I × ZMod p × (Bool × Bool)

private def Large (N : ℕ) (S : Finset I → Finset I → Finset X) (j : Rectangle I p) :=
  N ≤ (S j.1 j.2.1).card ∧ j.2.2.1 ≠ 0

def part (w : Bool × Bool) (k s : ZMod p) := coord w (ZMod.stdAddChar (k*s))

private theorem part_bound (w : Bool × Bool) (k s : ZMod p) : |part w k s| ≤ 1 :=
  coord_small _ _ (by simp [ZMod.stdAddChar_apply])

private theorem part_mean (w : Bool × Bool) (k : ZMod p) (hk : k ≠ 0) :
    ∑ s, part w k s = 0 := by
  unfold part
  rw [coord_sum,char_sum,if_neg hk]
  simp [coord]

/-- Every edge has one shift, reused in every rectangle containing it. -/
theorem rectangular_sample (hN : 0 < Fintype.card I) (hp : p ≤ 2^(Fintype.card I))
    (S : Finset I → Finset I → Finset X) :
    ∃ s : X → ZMod p, ∀ U V : Finset I, ∀ k : ZMod p, k ≠ 0 → ∀ w,
      ∑ i ∈ S U V, part w k (s i) ≤ 9 * √(Fintype.card I) * √(S U V).card := by
  classical
  let J := {j : Rectangle I p // Large (Fintype.card I) S j}
  have hh : (Fintype.card J:ℝ) < exp (4*Fintype.card I) := by
    refine lt_of_le_of_lt (Nat.cast_le.mpr (Fintype.card_subtype_le (Large (p := p) (Fintype.card I) S))) ?_
    simpa only [Rectangle,Fintype.card_prod,Fintype.card_finset,Fintype.card_bool,ZMod.card,
      mul_assoc] using budget hN hp
  obtain ⟨s,hs⟩ := partial_sample hN
    (fun j : J => part j.val.2.2.2 j.val.2.2.1)
    (fun j => S j.val.1 j.val.2.1) (fun j => j.property.1)
    (fun _ => part_bound _ _) (fun j => part_mean _ _ j.property.2) hh
  refine ⟨s, fun U V k hk w => ?_⟩
  by_cases hu : Fintype.card I ≤ (S U V).card
  · exact (hs ⟨(U,V,k,w),hu,hk⟩).le
  have he : ((S U V).card:ℝ) ≤ √(Fintype.card I) * √(S U V).card := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    gcongr
    omega
  calc
    _ ≤ ∑ _i ∈ S U V, (1:ℝ) :=
      sum_le_sum (fun i _ => (le_abs_self _).trans (part_bound _ _ _))
    _ = ((S U V).card:ℝ) := by simp
    _ ≤ _ := by linarith

private theorem split_estimate {N m a z : ℝ} (hN : 0 < N) (ha : 0 ≤ a)
    (edges : m*N ≤ a^2 + 3*a*N) (trivial : z ≤ m) (tail : z ≤ 9 * √N * √m) :
    z ≤ 18*a := by
  rcases le_total a N with h|h
  · have hh : m ≤ 4*a := by
      apply le_of_mul_le_mul_right _ hN
      nlinarith only [edges,mul_le_mul_of_nonneg_left h ha]
    linarith
  · have hh : √N*√m ≤ 2*a := by
      rw [← Real.sqrt_mul hN.le]
      exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [edges,mul_le_mul_of_nonneg_left h ha]⟩
    linarith

/-- Under the base graph edge-count estimate, each of the real and
imaginary sums has absolute value at most 18√(h|U||V|). -/
theorem rectangular_shifts (hN : 0 < Fintype.card I) (hp : p ≤ 2^(Fintype.card I))
    (h : ℕ) (S : Finset I → Finset I → Finset X)
    (edges : ∀ U V : Finset I, let a := √((h:ℝ) * U.card * V.card)
      ((S U V).card:ℝ)*Fintype.card I ≤ a^2 + 3*a*Fintype.card I) :
    ∃ s : X → ZMod p, ∀ U V : Finset I, ∀ k : ZMod p, k ≠ 0 →
      let z := ∑ i ∈ S U V, ZMod.stdAddChar (-(s i*k))
      let a := √((h:ℝ) * U.card * V.card)
      |z.re| ≤ 18*a ∧ |z.im| ≤ 18*a := by
  obtain ⟨s,hs⟩ := rectangular_sample hN hp S
  refine ⟨s,fun U V k hk => ?_⟩
  let z := ∑ i ∈ S U V, ZMod.stdAddChar (-(s i*k))
  let a := √((h:ℝ) * U.card * V.card)
  have he (w : Bool × Bool) : coord w z = ∑ i ∈ S U V, part w (-k) (s i) := by
    rcases w with ⟨_|_,_|_⟩ <;> simp [part,coord,z,Complex.re_sum,Complex.im_sum,mul_comm]
  have hb (w : Bool × Bool) : coord w z ≤ 18*a := by
    rw [he]
    apply split_estimate (by exact_mod_cast hN) (by positivity)
      (edges U V) _ (hs U V (-k) (neg_ne_zero.mpr hk) w)
    exact le_trans (sum_le_sum (s := S U V) (fun i _ =>
      (le_abs_self _).trans (part_bound w (-k) (s i)))) (by simp)
  exact ⟨abs_le.mpr ⟨neg_le.mp (hb (true,false)),hb (true,true)⟩,
    abs_le.mpr ⟨neg_le.mp (hb (false,false)),hb (false,true)⟩⟩

end UnitaryQFT.Product.Cyclic.Sample
