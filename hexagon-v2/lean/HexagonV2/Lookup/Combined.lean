import HexagonV2.Lookup.Sparse

/-!
# Local and global queries in one batch

Every live slot tests exactly one table bit. A local address uses the
table for the slot's own record. A distant address uses the common
table. The two sets of descriptions occupy independent registers.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {h v : ℕ}

theorem allSet_iff (x : Batch n h v u) (y : Data n v u) :
    AllSet x y ↔
      (∀ i, Answers (nearby x i) (y.1 i)) ∧ Answers (distant x) y.2 := by
  constructor
  · intro hs
    constructor
    · intro i j hj
      simp only [nearby,Bool.and_eq_true,Bool.not_eq_true'] at hj
      simpa only [hj.2,Bool.false_eq_true,if_false] using hs i j hj.1
    · intro j
      obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
      simp only [distant,Equiv.symm_apply_apply,Bool.and_eq_true]
      rintro ⟨ha,hb⟩
      simpa only [hb,if_true] using hs a b ha
  · rintro ⟨hl,hg⟩ i j hj
    cases hx : (x i j).2.1
    · exact hl i j (by simp [nearby,hj,hx])
    · have ht := hg (finProdFinEquiv (i,j))
      simpa [distant,hx,hj] using ht

structure Combined (n h k v u a b : ℕ) where
  groups : Reader (2^h) v a
  wide : SparseReader (n*2^h) k u b

namespace Combined

variable (R : Combined n h k v u a b)

abbrev Coins (R : Combined n h k v u a b) := (Fin n → R.groups.Coins) × R.wide.Coins
abbrev Input (R : Combined n h k v u a b) := Batch n h v u × R.Coins

def mask (x : Batch n h v u) : R.Coins :=
  (fun i => R.groups.mask (nearby x i),R.wide.mask (distant x))

def expected (x : Batch n h v u) : R.Coins :=
  (fun i => R.groups.expected (nearby x i),R.wide.expected (distant x))

def charge (z : R.Input) : R.Coins :=
  (fun i => R.groups.charge (nearby z.1 i,z.2.1 i),R.wide.charge (distant z.1,z.2.2))

def verify (z : R.Input × Data n v u) : Bool :=
  let v := fun i => R.groups.verify ((nearby z.1.1 i,z.1.2.1 i),z.2.1 i)
  decide (v = fun _ => true) && R.wide.verify ((distant z.1.1,z.1.2.2),z.2.2)

theorem valid (x : Batch n h v u) (r : R.Coins) (y : Data n v u) :
    R.verify ((x,r),y) = true ↔
      globals x ≤ 2^k ∧ Fits (R.mask x) (R.expected x) r ∧ AllSet x y := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,funext_iff,R.groups.valid,R.wide.valid,
    mask,expected,fits_prod,fits_array,allSet_iff,globals,forall_and]
  tauto

theorem correct (x : Batch n h v u) (r : R.Coins) (hx : globals x ≤ 2^k)
    (hr : Fits (R.mask x) (R.expected x) r) : R.charge (x,r) = R.mask x := by
  simp only [mask,expected,fits_prod,fits_array] at hr
  exact Prod.ext (funext fun i => R.groups.correct _ _ (hr.1 i)) (R.wide.correct _ _ hx hr.2)

theorem price_bound (x : Batch n h v u) (hx : globals x ≤ 2^k) :
    price (R.mask x) ≤ (a+b)*(locals x*(v+1)^3+globals x*(u+1)^3) := by
  rw [mask,price_prod]
  change price (fun i => R.groups.mask (nearby x i)) + price (R.wide.mask (distant x)) ≤ _
  rw [price_array,mul_add]
  apply Nat.add_le_add
  · rw [locals,sum_mul,mul_sum]
    refine sum_le_sum fun i _ => (R.groups.price_le _).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · apply (R.wide.price_le _ hx).trans
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

theorem width_le : width R.Coins ≤ (a+b)*(n*2^v+2^u) := by
  rw [width_prod,width_array,Fintype.card_fin]
  apply (Nat.add_le_add (Nat.mul_le_mul_left n R.groups.width_le) R.wide.width_le).trans
  ring_nf
  omega

end Combined

end HexagonV2.Lookup
