import UnitaryQFT.Product.Spectrum
import LinearQFT.Blocks.Factorization

/-! Splitting the original product phase into cyclic products and
the two small corrections in the last part of Appendix G. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix LinearQFT

def rotate (n p s x : ℕ) :=
  if s < n ∧ n ≤ p+s then 2^(p+s-n)*x else 0

def remainder (n p M s x y : ℕ) : ℝ :=
  if n ≤ s then 0 else
  if n ≤ p+s then -((2:ℝ)^s*x*y/2^n)/M else (2:ℝ)^s*x*y/2^n

variable {M n p : ℕ} [NeZero M]

theorem chunk (hm : M+1 = 2^p) (s x y : ℕ) :
    turn (remainder n p M s x y) *
      ZMod.stdAddChar ((rotate n p s x : ZMod M) * (y : ZMod M)) =
      turn ((2:ℝ)^s*x*y/2^n) := by
  by_cases hs : n ≤ s
  · have eq : ((2:ℝ)^s) = 2^n*2^(s-n) := by rw [← pow_add,Nat.add_sub_of_le hs]
    rw [eq,mul_assoc,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
    have hz := turn_nat (2^(s-n)*(x*y))
    push_cast at hz
    simp [remainder,rotate,hs,not_lt.mpr hs,hz]
  by_cases hn : n ≤ p+s
  · have hM : (M:ℝ)+1 = 2^p := by exact_mod_cast hm
    have hc : ∀ a : ℕ, ZMod.stdAddChar (a : ZMod M) = turn (a / (M:ℝ)) := by
      intro a
      rw [ZMod.stdAddChar_apply,ZMod.toCircle_natCast,turn,phase]
      push_cast
      ring_nf
    rw [← Nat.cast_mul,hc,← turn_add]
    congr 1
    simp only [remainder,rotate,hs,hn,lt_of_not_ge hs,if_true,if_false,and_self]
    push_cast
    have he : (2:ℝ)^(p+s-n) * 2^n = (M+1:ℝ)*2^s := by
      rw [← pow_add,Nat.sub_add_cancel hn,pow_add,hM]
    have hm0 : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    field_simp
    linear_combination x*y*he
  · simp [rotate,remainder,hs,hn]

variable {I : Type} [Fintype I]

theorem chunks (hm : M+1 = 2^p) (x y : Word n) (s a b : I → ℕ)
    (h : ∑ i, 2^(s i) * a i * b i = x.val*y.val) :
    turn (∑ i, remainder n p M (s i) (a i) (b i)) *
      wave (M := M) (fun i => (rotate n p (s i) (a i) : ZMod M))
        (fun i => (b i : ZMod M)) = χ (x*y) := by
  have he (S : Finset I) :
      turn (∑ i ∈ S, remainder n p M (s i) (a i) (b i)) *
        ZMod.stdAddChar (∑ i ∈ S, (rotate n p (s i) (a i) : ZMod M) * (b i : ZMod M)) =
        turn ((∑ i ∈ S, (2:ℝ)^(s i) * a i * b i) / 2^n) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi,sum_insert hi,add_div,turn_add,AddChar.map_add_eq_mul,
        mul_mul_mul_comm,chunk hm,ih,← turn_add]
  rw [wave,dotProduct,he]
  have hc := congrArg (Nat.cast : ℕ → ℝ) h
  push_cast at hc
  rw [hc,← Nat.cast_mul,← χ_nat,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

theorem chunk_error (hm : M+1 = 2^p) (x y : Word n) (s a b : I → ℕ)
    (h : ∑ i, 2^(s i) * a i * b i = x.val*y.val) (c : ℂ) :
    ‖c * wave (M := M) (fun i => (rotate n p (s i) (a i) : ZMod M))
        (fun i => (b i : ZMod M)) - χ (x*y)‖ =
    ‖c - turn (∑ i, remainder n p M (s i) (a i) (b i))‖ := by
  rw [← chunks hm x y s a b h,← sub_mul,norm_mul,wave_norm,mul_one]

omit [NeZero M] in
theorem pair_decomposition {J : Type} [Fintype J] (x y : Word n)
    (s a : I → ℕ) (r b : J → ℕ) (hx : ∑ i, 2^(s i) * a i = x.val)
    (hy : ∑ i, 2^(r i) * b i = y.val) :
    ∑ i : I × J, 2^(s i.1+r i.2) * a i.1 * b i.2 = x.val*y.val := by
  rw [← hx,← hy,Fintype.sum_prod_type,Finset.sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- Each chunk has at most nine partners in the cyclic layer. -/
theorem partners (q n p i : ℕ) (hp : p ≤ 8*q) (S : Finset ℕ) :
    (S.filter (fun j => q*(i+j) < n ∧ n ≤ p+q*(i+j))).card ≤ 9 := by
  let T := S.filter (fun j => q*(i+j) < n ∧ n ≤ p+q*(i+j))
  change T.card ≤ 9
  by_cases h : T.Nonempty
  · let m := T.min' h
    have hm := (mem_filter.mp (T.min'_mem h)).2
    have hs : T ⊆ Icc m (m+8) := by
      intro j hj
      have hh := (mem_filter.mp hj).2
      refine mem_Icc.mpr ⟨T.min'_le j hj,?_⟩
      have h₀ : n ≤ p + q*(i+m) := hm.2
      by_contra! hgt
      have he := Nat.mul_le_mul_left q (show i+m+8 ≤ i+j by omega)
      nlinarith
    exact (card_le_card hs).trans (by rw [Nat.card_Icc]; omega)
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp

theorem geometric (hm : M+1 = 2^p) (l : ℕ) :
    (1:ℝ)/M = (∑ i ∈ range l, 1/(2:ℝ)^(p*(i+1))) + 1/(M*(2:ℝ)^(p*l)) := by
  have hm0 : (M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have he : (2:ℝ)^p = M+1 := by exact_mod_cast hm.symm
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ih,sum_range_succ,add_assoc,Nat.mul_succ,pow_add]
    congr 1
    field_simp
    rw [he]

end UnitaryQFT.Product
