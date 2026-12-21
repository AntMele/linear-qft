import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
The nine colors and the rank-one matrices of Appendix F.
The first coordinate and the sum determine the ordered pair.
Distinct sums on unordered pairs leave only two ways for
consecutive matrices to multiply to zero.
-/
noncomputable section
namespace UnitaryQFT.Decoder
open Matrix
variable {F I : Type} [Field F] [CharP F 2]

structure Colors (α : I → F) : Prop where
  inj : Function.Injective α
  sums : ∀ i j k l, i ≠ j → k ≠ l → α i + α j = α k + α l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

theorem cube_pair {x y z w : F} (hxy : x ≠ y) (hs : x+y = z+w)
    (ht : x^3+y^3 = z^3+w^3) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hc (a b : F) : (a+b)^3 - (a^3+b^3) = (a*b)*(a+b) := by
    have h : (3:F) = 1 := by rw [show (3:F) = 2+1 by norm_num,CharTwo.two_eq_zero,zero_add]
    calc
      _ = 3*((a*b)*(a+b)) := by ring
      _ = _ := by rw [h,one_mul]
  have hp : x*y = z*w := by
    apply mul_right_cancel₀ (show x+y ≠ 0 from mt CharTwo.add_eq_zero.mp hxy)
    rw [← hc,hs,ht,hc]
  have hz : (x-z)*(x-w) = 0 := by linear_combination x*hs - hp
  rcases mul_eq_zero.mp hz with h|h
  · have := sub_eq_zero.mp h
    subst z
    exact .inl ⟨rfl,add_left_cancel hs⟩
  · have := sub_eq_zero.mp h
    subst w
    rw [add_comm z] at hs
    exact .inr ⟨rfl,add_left_cancel hs⟩

abbrev ColorField := GaloisField 2 8

theorem nine_colors : ∃ α : Fin 9 → ColorField, Colors α := by
  let L := GaloisField 2 4
  letI : Fintype L := Fintype.ofFinite _
  have hn : Fintype.card L = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    decide
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by rw [Fintype.card_fin,hn]; decide : Fintype.card (Fin 9) ≤ Fintype.card L)
  let e : (L × L) ≃ₗ[ZMod 2] ColorField := LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_prod,GaloisField.finrank 2 (n:=4) (by decide),
      GaloisField.finrank 2 (n:=8) (by decide)])
  refine ⟨fun i => e (f i,(f i)^3),fun _ _ h => f.injective
    (congrArg Prod.fst (e.injective h)),?_⟩
  intro i j k l hij _ he
  rw [← e.map_add,← e.map_add] at he
  have h := e.injective he
  have hu := cube_pair (f.injective.ne hij) (congrArg Prod.fst h) (congrArg Prod.snd h)
  simpa only [f.injective.eq_iff] using hu

abbrev M4 (F : Type) := Matrix (Fin 4) (Fin 4) F

def v (α : I → F) (p : I × I) : Fin 4 → F :=
  ![1, α p.1, α p.1 + α p.2, α p.1 * (α p.1 + α p.2)]

def reverseV (α : I → F) (p : I × I) : Fin 4 → F := fun i => v α p i.rev

def A (α : I → F) (p : I × I) : M4 F := vecMulVec (v α p) (reverseV α p)

omit [CharP F 2] in
theorem pairing (α : I → F) (p q : I × I) :
    reverseV α p ⬝ᵥ v α q =
      (α p.1 + α q.1) * ((α p.1 + α p.2) + (α q.1 + α q.2)) := by
  simp only [dotProduct,Fin.sum_univ_succ]
  change α p.1 * (α p.1 + α p.2) * 1 + ((α p.1 + α p.2) * α q.1 +
    (α p.1 * (α q.1 + α q.2) + (1 * (α q.1 * (α q.1 + α q.2)) + 0))) = _
  ring

variable {α : I → F}

theorem pairing_zero (h : Colors α) {p q : I × I} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    reverseV α p ⬝ᵥ v α q = 0 ↔ p.1 = q.1 ∨ p = q.swap := by
  rw [pairing,mul_eq_zero,CharTwo.add_eq_zero,CharTwo.add_eq_zero,h.inj.eq_iff]
  constructor
  · rintro (he|he)
    · exact .inl he
    rcases h.sums _ _ _ _ hp hq he with ⟨a,_⟩|⟨a,b⟩
    · exact .inl a
    · exact .inr (Prod.ext a b)
  · rintro (he|rfl)
    · exact .inl he
    · exact .inr (add_comm _ _)


omit [CharP F 2] in
theorem outer_entry (α : I → F) (p q : I × I) :
    vecMulVec (v α p) (reverseV α q) 0 3 = 1 := by
  change (1:F)*1 = 1
  simp

theorem matrix_zero (h : Colors α) {p q : I × I} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    A α p * A α q = 0 ↔ p.1 = q.1 ∨ p = q.swap := by
  rw [← pairing_zero h hp hq,A,A,vecMulVec_mul_vecMulVec,vecMulVec_smul]
  constructor
  · intro he
    have := congrArg (fun M : M4 F => M 0 3) he
    simpa only [smul_apply,smul_eq_mul,outer_entry,mul_one,zero_apply] using this
  · intro he
    rw [he,zero_smul]

variable {B : Type}

def compatible (e : B → I × I) (x y : B) : Prop :=
  (e x).1 ≠ (e y).1 ∧ e x ≠ (e y).swap

/-- Only the inner pairings enter the scalar. The outer vectors stay
nonzero because the first coordinate of each v is one. -/
theorem rank_product (h : Colors α) (e : B → I × I) (c : B → F)
    (he : ∀ b, (e b).1 ≠ (e b).2) (hc : ∀ b, c b ≠ 0)
    (x : B) (xs : List B) (hs : (x::xs).IsChain (compatible e)) :
    ∃ (z : F) (q : I × I), z ≠ 0 ∧
      ((x::xs).map fun b => c b • A α (e b)).prod =
        z • vecMulVec (v α (e x)) (reverseV α q) := by
  induction xs generalizing x with
  | nil => exact ⟨c x,e x,hc x,by simp [A]⟩
  | cons y ys ih =>
    obtain ⟨hh,ht⟩ := List.isChain_cons_cons.mp hs
    obtain ⟨z,q,hz,heq⟩ := ih y ht
    let a := reverseV α (e x) ⬝ᵥ v α (e y)
    have ha : a ≠ 0 := (pairing_zero h (he x) (he y)).not.mpr (not_or.mpr hh)
    refine ⟨c x * (z*a),q,mul_ne_zero (hc x) (mul_ne_zero hz ha),?_⟩
    rw [List.map_cons,List.prod_cons,heq,Matrix.smul_mul,Matrix.mul_smul,A,
      vecMulVec_mul_vecMulVec,vecMulVec_smul,smul_smul,smul_smul,mul_assoc]

theorem rank_product_ne_zero (h : Colors α) (e : B → I × I) (c : B → F)
    (he : ∀ b, (e b).1 ≠ (e b).2) (hc : ∀ b, c b ≠ 0)
    {xs : List B} (hs : xs.IsChain (compatible e)) :
    (xs.map fun b => c b • A α (e b)).prod ≠ 0 := by
  cases xs with
  | nil => simp
  | cons x xs =>
    obtain ⟨z,q,hz,heq⟩ := rank_product h e c he hc x xs hs
    rw [heq]
    intro hzero
    have he := congrArg (fun M : M4 F => M 0 3) hzero
    exact hz (by simpa only [smul_apply,smul_eq_mul,outer_entry,mul_one,zero_apply] using he)

open Polynomial

/-- The sum of the individual degrees is an upper bound even when the
coefficient ring has zero divisors. At that index only one term enters. -/
theorem leading_product {R : Type} [Semiring R] (f : B → R[X]) (m : B → ℕ)
    (hm : ∀ b, (f b).natDegree ≤ m b) (xs : List B) :
    (xs.map f).prod.natDegree ≤ (xs.map m).sum ∧
    (xs.map f).prod.coeff (xs.map m).sum =
      (xs.map fun b => (f b).coeff (m b)).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons]
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add (hm x) ih.1),?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le (hm x) ih.1,ih.2]

theorem distinct_from_identity (h : Colors α) (e : B → I × I) (c : B → F)
    (he : ∀ b, (e b).1 ≠ (e b).2) (hc : ∀ b, c b ≠ 0)
    (f : B → (M4 F)[X]) (m : B → ℕ) (hm : ∀ b, (f b).natDegree ≤ m b)
    (ht : ∀ b, (f b).coeff (m b) = c b • A α (e b))
    {xs : List B} (hs : xs.IsChain (compatible e))
    {d : ℕ} (hpos : 0 < (xs.map m).sum) (hd : (xs.map m).sum ≤ d) :
    ¬ X^(d+1) ∣ (xs.map f).prod - 1 := by
  intro hi
  have hh := X_pow_dvd_iff.mp hi _ (Nat.lt_succ_of_le hd)
  rw [coeff_sub,coeff_one,if_neg (Nat.ne_of_gt hpos),sub_zero,
    (leading_product f m hm xs).2] at hh
  simp only [ht] at hh
  exact rank_product_ne_zero h e c he hc hs hh

/-- A group element has the form 1 + f. Its address consists of the
coefficients of f, whose matrices all have the same first color. -/
structure Address (α : I → F) (i : I) (j : ℕ → I) (u : ℕ) (f : (M4 F)[X]) : Prop where
  different : ∀ n, i ≠ j n
  zero : f.coeff 0 = 0
  degree : f.natDegree ≤ u
  shape : ∀ n, ∃ a : F, f.coeff n = a • A α (i, j n)

namespace Address
variable {i : I} {j : ℕ → I} {u : ℕ} {f g : (M4 F)[X]}

omit [CharP F 2] in
theorem add (hf : Address α i j u f) (hg : Address α i j u g) :
    Address α i j u (f+g) := by
  refine ⟨hf.different,by rw [coeff_add,hf.zero,hg.zero,zero_add],
    (natDegree_add_le _ _).trans (max_le hf.degree hg.degree),fun n => ?_⟩
  obtain ⟨a,ha⟩ := hf.shape n
  obtain ⟨b,hb⟩ := hg.shape n
  exact ⟨a+b,by rw [coeff_add,ha,hb,add_smul]⟩

theorem product (h : Colors α) (hf : Address α i j u f) (hg : Address α i j u g) :
    (1+f)*(1+g) = 1+(f+g) := by
  have he : f*g = 0 := by
    ext1 n
    rw [coeff_mul,coeff_zero]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    obtain ⟨c,hc⟩ := hf.shape a
    obtain ⟨d,hd⟩ := hg.shape b
    change f.coeff a * g.coeff b = _
    rw [hc,hd,Matrix.smul_mul,Matrix.mul_smul,
      (matrix_zero h (p:=(i,j a)) (q:=(i,j b)) (hf.different _) (hg.different _)).mpr (.inl rfl),
      smul_zero,smul_zero]
  rw [_root_.add_mul,one_mul,_root_.mul_add,mul_one,he]
  abel

theorem involution (h : Colors α) (hf : Address α i j u f) :
    (1+f)*(1+f) = 1 := by
  rw [product h hf hf]
  have he : f+f = 0 := by
    ext1 n
    rw [coeff_add,coeff_zero]
    ext a b
    exact CharTwo.add_self_eq_zero _
  rw [he,add_zero]

omit [CharP F 2] in
theorem leading (hf : Address α i j u f) (h : f ≠ 0) :
    0 < f.natDegree ∧ (1+f).natDegree ≤ f.natDegree ∧
    ∃ c : F, c ≠ 0 ∧ (1+f).coeff f.natDegree = c • A α (i,j f.natDegree) := by
  have ht := leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree] at ht
  have hp : f.natDegree ≠ 0 := fun he => ht (by rw [he,hf.zero])
  obtain ⟨c,hc⟩ := hf.shape f.natDegree
  refine ⟨Nat.pos_of_ne_zero hp,(natDegree_add_le _ _).trans (by simp),c,?_,?_⟩
  · intro he
    exact ht (by rw [hc,he,zero_smul])
  · rw [coeff_add,coeff_one,if_neg hp,zero_add,hc]

end Address

/-- A nonempty path of compatible moves cannot become the identity
after truncation, provided that its scales sum to at most d. -/
theorem path_not_identity (h : Colors α) (i : B → I) (j : B → ℕ → I)
    (u : B → ℕ) (f : B → (M4 F)[X])
    (hf : ∀ b, Address α (i b) (j b) (u b) (f b)) (hn : ∀ b, f b ≠ 0)
    {xs : List B} (hx : xs ≠ [])
    (hs : xs.IsChain (compatible fun b => (i b,j b (f b).natDegree)))
    {d : ℕ} (hd : (xs.map u).sum ≤ d) :
    ¬ X^(d+1) ∣ (xs.map fun b => 1 + f b).prod - 1 := by
  have hh (b) := (hf b).leading (hn b)
  choose c hc ht using fun b => (hh b).2.2
  let m := fun b => (f b).natDegree
  have hu (ys : List B) : (ys.map m).sum ≤ (ys.map u).sum := by
    induction ys with
    | nil => simp
    | cons b ys ih => exact Nat.add_le_add (hf b).degree ih
  apply distinct_from_identity h _ c (fun b => (hf b).different _) hc
    (fun b => 1 + f b) m (fun b => (hh b).2.1) ht hs _ ((hu xs).trans hd)
  cases xs with
  | nil => contradiction
  | cons b ys => exact (hh b).1.trans_le (Nat.le_add_right _ _)


omit [CharP F 2] in
/-- Buckets of distinct colors intersect only at their identity
when both are based at the identity. -/
theorem address_intersection (h : Colors α) {i k : I} (hik : i ≠ k)
    {j l : ℕ → I} {u w : ℕ} {f : (M4 F)[X]}
    (hf : Address α i j u f) (hg : Address α k l w f) : f = 0 := by
  ext1 n
  obtain ⟨a,ha⟩ := hf.shape n
  obtain ⟨b,hb⟩ := hg.shape n
  have he := ha.symm.trans hb
  have hab := congrArg (fun M : M4 F => M 0 3) he
  simp only [A,smul_apply,smul_eq_mul,outer_entry,mul_one] at hab
  subst b
  have hz := congrArg (fun M : M4 F => M 1 3) he
  change a * (α i * 1) = a * (α k * 1) at hz
  have hzero : a = 0 := by
    by_contra hn
    simp only [mul_one] at hz
    exact hik (h.inj (mul_left_cancel₀ hn hz))
  rw [ha,hzero,zero_smul,coeff_zero]

/-- Every distinct residue with fixed constant matrix has a different
list of d matrices, each of which occupies 16 bytes. -/
theorem residue_count {B : Type} [Fintype B] (d : ℕ) (f : B → (M4 ColorField)[X])
    (h0 : ∀ b, (f b).coeff 0 = 1)
    (hinj : ∀ a b, X^(d+1) ∣ f a - f b → a = b) :
    Fintype.card B ≤ 2^(128*d) := by
  letI : Fintype ColorField := Fintype.ofFinite _
  let code := fun b (k : Fin d) (i j : Fin 4) => (f b).coeff (k.val+1) i j
  have he : Function.Injective code := by
    intro a b hab
    apply hinj a b
    rw [X_pow_dvd_iff]
    intro n hn
    rw [coeff_sub,sub_eq_zero]
    cases n with
    | zero => rw [h0,h0]
    | succ n =>
      ext i j
      exact congrFun (congrFun (congrFun hab ⟨n,by omega⟩) i) j
  have hh : Fintype.card ColorField = 2^8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 8 (by decide)]
  apply (Fintype.card_le_of_injective code he).trans
  simp only [Fintype.card_fun,Fintype.card_fin,hh,← pow_mul]
  exact le_rfl

end UnitaryQFT.Decoder
