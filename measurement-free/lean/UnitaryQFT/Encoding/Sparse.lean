import UnitaryQFT.Encoding.Decoder
import UnitaryQFT.Phases.Pivots

/-! Fair-bit sampling in Appendix J. A flag chooses either the zero
group or a literal group of k bits. A literal zero is rejected. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

abbrev Panel (n k : ℕ) := Fin n → Bits k
abbrev Flags (n k : ℕ) := Fin n → Bool × Bits k
abbrev Key (a n k : ℕ) := Fin (2^a) × Panel n k
abbrev Seed (a n k m : ℕ) := Fin 4 × Fin (2^a) × Flags n k × Fin (2^m)

variable {a n k m : ℕ}

def blank : Bits k := fun _ => false
def literal (q : Bool × Bits k) := if q.1 then q.2 else blank
def validFlag (q : Bool × Bits k) : Bool := !q.1 || decide (q.2 ≠ blank)

def readGroups (b : Flags n k) : Panel n k := fun i => literal (b i)
def clean (b : Flags n k) := ∀ i, validFlag (b i) = true
instance (b : Flags n k) : Decidable (clean b) := by unfold clean; infer_instance

def active (x : Panel n k) := (univ.filter fun i => x i ≠ blank).card
def weight (x : Key a n k) := a + n + k * active x.2
def budget (a n k m : ℕ) := 2 + a + (1+k)*n + m

theorem seed_card (a n k m : ℕ) : Fintype.card (Seed a n k m) = 2^budget a n k m := by
  simp only [Seed,Flags,Bits,Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    budget,pow_add,pow_mul,pow_one]
  ring

theorem flag_count (x : Bits k) :
    (∑ q : Bool × Bits k, if validFlag q = true ∧ literal q = x then (1:ℕ) else 0) =
      if x = blank then 2^k else 1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases hx : x = blank
  · subst x
    simp [validFlag,literal,Bits]
  · have hh (z : Bits k) : z ≠ blank ∧ z = x ↔ z = x :=
      ⟨And.right,fun hz => ⟨hz ▸ hx,hz⟩⟩
    simp [validFlag,literal,hx,Ne.symm hx,hh]

theorem groups_count (x : Panel n k) :
    (∑ b : Flags n k, if clean b ∧ readGroups b = x then (1:ℕ) else 0) =
      2^(k*(n-active x)) := by
  let f := fun (i : Fin n) (q : Bool × Bits k) =>
    if validFlag q = true ∧ literal q = x i then (1:ℕ) else 0
  have he (b : Flags n k) : (if clean b ∧ readGroups b = x then (1:ℕ) else 0) =
      ∏ i, f i (b i) := by
    simp [f,prod_boole,forall_and,clean,funext_iff,readGroups]
  have hc : (univ.filter fun i => x i = blank).card = n-active x := by
    have hu := filter_card_add_filter_neg_card_eq_card (s := univ) (fun i => x i = blank)
    simp only [card_univ,Fintype.card_fin] at hu
    unfold active
    exact Nat.eq_sub_of_add_eq hu
  have hv := Fintype.prod_sum f
  simp_rw [he]
  rw [← hv]
  simp only [f,flag_count]
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one,hc,pow_mul]

def ones (x : Panel n k) := ∑ i, (univ.filter fun j => x i j = true).card

theorem active_le (x : Panel n k) : active x ≤ ones x := by
  rw [active,card_filter]
  apply sum_le_sum
  intro i _
  split_ifs with h
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Bool.eq_true_of_not_eq_false hj⟩⟩
  · exact Nat.zero_le _

theorem weight_le (x : Key a n k) {t : ℕ} (ht : ones x.2 ≤ 4*t) :
    weight x ≤ a+n+4*k*t := by
  have hh := Nat.mul_le_mul_left k ((active_le x.2).trans ht)
  unfold weight
  nlinarith

end UnitaryQFT.Encoding.Sparse
