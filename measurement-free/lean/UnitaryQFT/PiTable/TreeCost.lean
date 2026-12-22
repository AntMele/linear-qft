import UnitaryQFT.PiTable.Tree

/-! Each level costs O(2^p (p+1)^17) bit operations. The two recursive calls at a node use the same local precision. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

theorem price_level (h : d ≤ p) (e : ℕ) :
    time (extent p d) e ≤ (64*6^e)*2^d*(p+1)^(e+1) := by
  have he : extent p d+1 ≤ 6*(p+1) := by
    have := extent_le p
    unfold extent at *
    omega
  calc
    _ ≤ 2^d*(64*(p+1))*(6*(p+1))^e := by
      rw [time,extent,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (upper p)) (Nat.pow_le_pow_left he _)
    _ = _ := by rw [mul_pow,pow_succ];ring

theorem merge_price {m : ℕ} (hm : Budget (multiply a) m) (z r : Node) :
    (merge a z r).cost ≤ 5*m + 4*scan (2^a) := by
  unfold merge;dsimp only
  apply Nat.add_le_add_right
  exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (hm ..) (hm ..)) (hm ..)) (hm ..)) (hm ..)).trans (by omega)

theorem merge_budget :
    ∃ C : ℕ, ∀ p d, d ≤ p → ∀ z r : Node,
      (merge (extent p d) z r).cost ≤ C*2^d*(p+1)^17 := by
  obtain ⟨A,hA⟩ := multiply_budget
  obtain ⟨C,hC⟩ := scan_bound
  refine ⟨(5*A+8*C)*(64*6^16),fun p d hd z r => ?_⟩
  let a := extent p d
  have hw : 2^a+1 ≤ 2*time a 16 := by
    have ht := raise a (by decide : 0 ≤ 16)
    simp only [time,pow_zero,mul_one] at ht
    have : 0 < 2^a := by positivity
    unfold time;omega
  have hs := (hC _).trans (Nat.mul_le_mul_left _ hw)
  refine (merge_price (hA a) z r).trans ?_
  calc
    _ ≤ 5*(A*time a 16)+4*(C*(2*time a 16)) :=
      Nat.add_le_add (by unfold time;rw [mul_assoc A]) (Nat.mul_le_mul_left _ hs)
    _ = (5*A+8*C)*time a 16 := by ring
    _ ≤ _ := (Nat.mul_le_mul_left _ (price_level hd 16)).trans_eq (by ring)

theorem leaf_bound (p : ℕ) : baseCost p ≤ 600000*(p+1)^17 := by
  refine le_trans ?_ (Nat.mul_le_mul_left 600000 (Nat.pow_le_pow_right (by omega)
    (by decide : 2 ≤ 17)))
  unfold baseCost Exact.Fee.mul Exact.Fee.plus
  ring_nf;omega

theorem tree_budget :
    ∃ B : ℕ, ∀ b p d, d ≤ p → ∀ i, (tree p b d i).cost ≤ (d+1)*(B*2^d*(p+1)^17) := by
  obtain ⟨C,hC⟩ := merge_budget
  refine ⟨C+600000,fun b p d hd i => ?_⟩
  induction d generalizing i with
  | zero =>
    simp only [tree,pow_zero,zero_add,one_mul,mul_one]
    exact (leaf_bound p).trans (Nat.mul_le_mul_right _ (by omega))
  | succ d ih =>
    rw [tree]
    dsimp only
    refine (Nat.add_le_add (Nat.add_le_add (ih (by omega) i) (ih (by omega) _))
      (hC p (d+1) hd _ _)).trans ?_
    rw [pow_succ]
    ring_nf
    omega

theorem tree_time :
    ∃ B : ℕ, ∀ p b, (tree p b p 0).cost ≤ B*time p 18 := by
  obtain ⟨C,hC⟩ := tree_budget
  exact ⟨C,fun p b => (hC b p p le_rfl 0).trans_eq
    (by rw [time,show 18=17+1 by decide,pow_succ];ring)⟩

end UnitaryQFT.Preprocessing.PiTable
