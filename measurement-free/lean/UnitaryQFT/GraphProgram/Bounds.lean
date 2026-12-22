import UnitaryQFT.GraphProgram.Rectangle
import UnitaryQFT.GraphProgram.Ports
import UnitaryQFT.Classical.Cost

/-! Operand widths in the two finite tests. For an integer bound W on each dimension, the largest expression in a rectangle test is at most W⁸. A table probe only needs modular additions and comparisons. -/
namespace UnitaryQFT.Preprocessing.Graph.Program
open Product.Cyclic

variable {p n M b r g T W : ℕ} [NeZero p] [NeZero M]

def grade (M p n b r g T : ℕ) := n*p + M + D b + r + g + T + 8192
def width (W : ℕ) := 8 * digits W

theorem degree_le (b : ℕ) (i : Fin 5) : degree b i ≤ D b := by
  rw [←Port.group_card]
  exact Finset.card_le_univ _

theorem fits (hw : 0 < W) : W^8 < 2^width W := by
  have ht := Nat.le_pow_clog (by decide : 1 < 2) (2*W)
  unfold width digits
  rw [mul_comm 8,pow_mul]
  exact Nat.pow_lt_pow_left (by omega) (by decide)

omit [NeZero M] in
theorem rectangle_sizes (X : Config p b n) (i : Fin 5) (U V : Subset p n)
    (hw : W = grade M p n b r g T) :
    let e := count X i U V
    let a := degree b i * U.card * V.card
    let N := n*p
    e ≤ W^2 ∧ a ≤ W^3 ∧ e*N ≤ W^3 ∧ (e*N-a)^2 < 2^width W ∧
    (g*N)^2*a < 2^width W := by
  have h₀ : 0 < W := by rw [hw];unfold grade;omega
  have hN : n*p ≤ W := by rw [hw];unfold grade;omega
  have hg : g ≤ W := by rw [hw];unfold grade;omega
  have hu := (side_bound U).trans hN
  have hv := (side_bound V).trans hN
  have hd := (degree_le b i).trans (show D b ≤ W by rw [hw];unfold grade;omega)
  intro e a N
  have he : e ≤ W^2 := (edge_bound X i U V).trans (by rw [sq];gcongr)
  have ha : a ≤ W^3 := by unfold a;rw [pow_succ,sq];gcongr
  have he' : e*N ≤ W^3 := by rw [pow_succ];exact Nat.mul_le_mul he hN
  refine ⟨he,ha,he',lt_of_le_of_lt ?_ (fits h₀),lt_of_le_of_lt ?_ (fits h₀)⟩
  · have := (Nat.sub_le (e*N) a).trans he'
    apply (Nat.pow_le_pow_left this 2).trans
    rw [←pow_mul]
    exact Nat.pow_le_pow_right h₀ (by decide)
  · have hm : g*N ≤ W^2 := by rw [sq];exact Nat.mul_le_mul hg hN
    apply (Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) ha).trans
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right h₀ (by decide)

omit [NeZero p] in
theorem magnitudes (x : ZMod M) (hw : W = grade M p n b r g T) {K : ℕ} (hk : K ≤ 8192) :
    x.val < W ∧ mag x ≤ W ∧ K*mag x < 2^width W ∧ 2*M < 2^width W := by
  have h : M ≤ W := by rw [hw];unfold grade;omega
  have h₁ : 8192 ≤ W := by rw [hw];unfold grade;omega
  have hh : W*W < 2^width W := by
    rw [←sq]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0 < W) (by decide : 2 ≤ 8))
      (fits (by omega))
  have hz : mag x ≤ W := (ZMod.natAbs_valMinAbs_le x).trans (by omega)
  exact ⟨(ZMod.val_lt x).trans_le h,hz,lt_of_le_of_lt (Nat.mul_le_mul (hk.trans h₁) hz) hh,
    lt_of_le_of_lt (Nat.mul_le_mul (by omega) h) hh⟩

end UnitaryQFT.Preprocessing.Graph.Program
