import UnitaryQFT.Decoder.VoteDecode

/-! Generating the larger bucket checks from the first-scale checks.
The conversion between local addresses must extend to an additive
map on parity-locator pairs, allowing an affine address offset. -/
noncomputable section
namespace UnitaryQFT.Voting.Partitions
open Finset
open scoped symmDiff

variable {I : Type} [DecidableEq I] {P : Partitions I}

/-- Appending address bits is linear. Translating by a fixed offset
contributes the offset once exactly when the child parity is odd. -/
def extend {u v : ℕ} (a : (Fin (8*u) → ZMod 2) →+ (Fin (8*v) → ZMod 2))
    (b : Fin (8*v) → ZMod 2) : Check u →+ Check v where
  toFun x := (x.1,a x.2 + x.1 • b)
  map_zero' := by ext <;> simp
  map_add' x y := by
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_add,Prod.fst_add,map_add,add_smul]
      abel

theorem extend_addr {u v : ℕ} (a : (Fin (8*u) → ZMod 2) →+ (Fin (8*v) → ZMod 2))
    (b : Fin (8*v) → ZMod 2) (x : Fin (8*u) → ZMod 2) :
    extend a b (1,x) = (1,a x + b) := by simp [extend]

/-- Data for a disjoint refinement of the buckets. At each step
u+1 is the scale of the child and u+2 that of the parent. -/
structure Refinement (P : Partitions I) where
  children : ℕ → Color → I → Finset I
  cover : ∀ u c i, (children u c i).biUnion (P.bucket (u+1) c) = P.bucket (u+2) c i
  disjoint : ∀ u c i, Set.PairwiseDisjoint (↑(children u c i) : Set I) (P.bucket (u+1) c)
  lift : ∀ u : ℕ, Color → I → I → (Check (u+1) →+ Check (u+2))
  local_addr : ∀ u c i j, j ∈ children u c i → ∀ z ∈ P.bucket (u+1) c j,
    lift u c i j (1,P.addr (u+1) c z) = (1,P.addr (u+2) c z)

variable (D : Refinement P)

/-- The decoder never queries a check at scale zero. -/
def Refinement.merge (C : Color → I → Check 1) : (u : ℕ) → Color → I → Check u
  | 0, _, _ => 0
  | 1, c, i => C c i
  | u+2, c, i => ∑ j ∈ D.children u c i, D.lift u c i j (merge C (u+1) c j)

theorem Refinement.merge_eq (X : Finset I) (u : ℕ) (c : Color) (i : I) :
    D.merge (P.checks X 1) (u+1) c i = P.checks X (u+1) c i := by
  induction u generalizing i with
  | zero => rfl
  | succ u ih =>
    rw [Refinement.merge]
    simp_rw [ih]
    unfold checks
    rw [← D.cover u c i,sum_biUnion (D.disjoint u c i)]
    refine sum_congr rfl fun j hj => ?_
    rw [map_sum]
    refine sum_congr rfl fun z hz => ?_
    by_cases h : z ∈ X
    · simp [h,D.local_addr u c i j hj z hz]
    · simp [h]

variable [Fintype I]

include D in
theorem decode_first (X E : Finset I) (t : ℕ) :
    P.decode (D.merge (P.checks X 1)) (X ∆ E) t = X ∆ P.residual E t := by
  rw [← decode_eq]
  induction t with
  | zero => rfl
  | succ u ih =>
    rw [decode,decode,ih]
    simp only [D.merge_eq]

open LinearQFT Subword

/-- Only the first bucket checks need to be supplied as side data. -/
theorem first_failure {mate : Mate I} {t k : ℕ} (sep : P.Separated mate t)
    (Q : I → Law Bool) (hp : ∀ i, (Q i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) :
    (independent Q).prob (fun e => ∃ X : Finset I,
      P.decode (D.merge (P.checks X 1)) (X ∆ univ.filter (fun i => e i = true)) t ≠ X) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  refine (Law.prob_mono _ ?_).trans (P.decode_failure sep Q hp hk ht)
  rintro e ⟨X,hX⟩
  exact ⟨X, by rw [decode_first] at hX; rw [decode_eq]; exact hX⟩

end UnitaryQFT.Voting.Partitions
