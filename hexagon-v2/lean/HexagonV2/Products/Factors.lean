import HexagonV2.Products.Terms

/-!
# Factoring the product of active Taylor terms

The owner of a slot determines its group index. An unused slot has
value one. A failed test in any active slot annihilates the whole
product. Otherwise we collect the phases in the numerator and sum
the exponents in the denominator.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT
open HexagonV2.Physical HexagonV2.Atoms HexagonV2.Factorial
open HexagonV2.Expansion HexagonV2.Transport HexagonV2.Arrange
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c n H h : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def accepts (t D : ℕ) (α β : Correction.Data q g) (f : Field p) : Prop :=
  f.1.1 = true → selected t D f.2.1.val α β f.2.2

theorem clean_iff (t D : ℕ) (α β : Correction.Data q g) (z : Records n H p) :
    clean t D α β z ↔ ∀ i j, accepts t D α β (fields z i j) := by
  constructor
  · rintro ⟨hl,ha,hd,hb⟩ i j h
    exact ⟨hl i j h,ha i j h,hb i j h,hd i j h⟩
  · intro h
    exact ⟨fun i j e => (h i j e).1,fun i j e => (h i j e).2.1,
      fun i j e => (h i j e).2.2.2,fun i j e => (h i j e).2.2.1⟩

theorem phase_eq (q t g D : ℕ) (f : Field p) :
    flagValue (flag q t g D f) =
      if proper q t g D f then (if f.1.1 then Atoms.sign f.2.2.1 else 1) else 0 := by
  cases ha : f.1.1 <;> cases hn : neg f.2.2.1 <;>
    simp [flagValue,flag,Atoms.sign,ha,hn,proper]

theorem active_term (t D : ℕ) (α β : Correction.Data q g) (f : Field p)
    (r : Option (Fin m)) (hu : f.1.1 = r.isSome)
    (hi : ∀ i, r = some i → f.2.1.val = i.val) :
    evalAt (Atoms.term t D α β) r f.2.2 =
      if accepts t D α β f then
        flagValue (flag q t g D f) / 2^(if f.1.1 then exponent q f.2.2 else 0)
      else 0 := by
  rw [phase_eq]
  cases r with
  | none => simp [evalAt,accepts,proper,hu]
  | some i =>
    have he := hi i rfl
    by_cases h : selected t D i.val α β f.2.2
    · simp [evalAt,Atoms.term,accepts,proper,hu,he,h,h.1]
    · simp [evalAt,Atoms.term,accepts,hu,he,h]

theorem owner_val (hm : m ≤ 2^p) (x J : Counts m p) (addr : Labels m n p)
    (z : Sheet n H (Label p)) (i : Fin n) (j : Fin H) (k : Fin m)
    (he : owner x addr i j = some k) :
    (fields (layout x J addr z) i j).2.1.val = k.val := by
  cases hv : addr i with
  | none => simp [owner,hv] at he
  | some d =>
    obtain ⟨r,l⟩ := d
    simp only [owner,hv] at he
    split at he
    · obtain rfl := Option.some.inj he
      simp only [fields,layout,describe,hv,ZMod.val_natCast_of_lt (l.isLt.trans_le hm)]
    · contradiction

theorem factors_eq (hm : m ≤ 2^p) (t D : ℕ) (α β : Correction.Data q g)
    (x J : Counts m p) (addr : Labels m n p) (z : Sheet n H (Label p)) :
    factors x addr (Atoms.term t D α β) z =
      if clean t D α β (layout x J addr z) then
        dots q t g D (layout x J addr z) / 2^weight q (layout x J addr z)
      else 0 := by
  let v := layout x J addr z
  have he (i : Fin n) (j : Fin H) :
      evalAt (Atoms.term t D α β) (owner x addr i j) (z i j) =
        if accepts t D α β (fields v i j) then
          flagValue (flag q t g D (fields v i j)) /
            2^(if (fields v i j).1.1 then exponent q (v.2 i j) else 0)
        else 0 :=
    active_term t D α β (fields v i j) _ (is_used x J addr i j) (owner_val hm x J addr z i j)
  unfold factors
  by_cases h : clean t D α β v
  · rw [if_pos h,dots,weight,← prod_pow_eq_pow_sum,← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_pow_eq_pow_sum,← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [he,if_pos ((clean_iff t D α β v).mp h i j)]
  · rw [if_neg h]
    rw [clean_iff] at h
    push_neg at h
    obtain ⟨i,j,hij⟩ := h
    refine prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) ?_)
    rw [he,if_neg hij]

end HexagonV2.Ports
