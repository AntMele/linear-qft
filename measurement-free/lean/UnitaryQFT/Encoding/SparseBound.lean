import UnitaryQFT.Encoding.Counting
import UnitaryQFT.Encoding.Sparse

/-! A bound obtained by counting the group assignments. Every nonzero
group costs k bits in addition to the one flag per group. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch Sparse

variable {J : Type} [Fintype J] [DecidableEq J] {k n t : ℕ}

def packPanel (e : J ↪ Fin n × Fin k) (S : Finset J) : Panel n k :=
  fun i j => decide ((i,j) ∈ S.map e)

omit [Fintype J] in
theorem packPanel_injective (e : J ↪ Fin n × Fin k) : Function.Injective (packPanel e) := by
  intro S T he
  ext j
  have hh := congrFun (congrFun he (e j).1) (e j).2
  simpa [packPanel] using hh

omit [Fintype J] [DecidableEq J] in
theorem packPanel_active (e : J ↪ Fin n × Fin k) (S : Finset J) :
    active (packPanel e S) ≤ S.card := by
  unfold active
  have hs : (univ.filter fun i => packPanel e S i ≠ blank) ⊆ (S.map e).image Prod.fst := by
    intro i hi
    obtain ⟨j,hj⟩ := Function.ne_iff.mp (mem_filter.mp hi).2
    exact mem_image.mpr ⟨(i,j),by simpa [packPanel,blank] using hj,rfl⟩
  exact (card_le_card hs).trans (card_image_le.trans (card_map ..).le)

omit [Fintype J] [DecidableEq J] in
theorem sparse_count (S : Finset J) (e : J → Panel n k)
    (hi : Set.InjOn e S) (ht : ∀ x ∈ S, active (e x) ≤ t) : S.card ≤ 2^(n+k*t) := by
  classical
  let f := fun (x : J) (b : Flags n k) =>
    if clean b ∧ readGroups b = e x then (1:ℕ) else 0
  have hb (b : Flags n k) : ∑ x ∈ S, f x b ≤ 1 := by
    simp only [f,sum_boole,Nat.cast_id]
    refine card_le_one.mpr ?_
    intro x hx y hy
    exact hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
      ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2)
  have he (x : J) (hx : x ∈ S) : 2^(k*n) ≤ (∑ b, f x b) * 2^(k*t) := by
    rw [show ∑ b, f x b = _ from groups_count (e x), ← pow_add, ← Nat.mul_add]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left k (by have := ht x hx; omega))
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^(k*n))
  calc
    _ = ∑ _x ∈ S, 2^(k*n) := by simp
    _ ≤ ∑ x ∈ S, (∑ b, f x b) * 2^(k*t) := sum_le_sum he
    _ = (∑ b, ∑ x ∈ S, f x b) * 2^(k*t) := by rw [← sum_mul,sum_comm]
    _ ≤ (∑ _b : Flags n k, 1) * 2^(k*t) := Nat.mul_le_mul_right _ (sum_le_sum fun b _ => hb b)
    _ = 2^(n+k*t)*2^(k*n) := by
      simp only [sum_const,card_univ,smul_eq_mul,mul_one,Flags,Bits,Fintype.card_fun,
        Fintype.card_fin,Fintype.card_bool,Fintype.card_prod,pow_add,mul_pow,← pow_mul]
      ring

theorem small_bound {J : Type} [Fintype J] [DecidableEq J] {k : ℕ} (_hk : 0 < k)
    (t n : ℕ) (h : Fintype.card J ≤ n*k) :
    (small t (univ : Finset J)).card ≤ 2^(n+k*t) := by
  have hc : Fintype.card J ≤ Fintype.card (Fin n × Fin k) := by simpa using h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  apply sparse_count _ (packPanel e) (packPanel_injective e).injOn
  intro S hS
  exact (packPanel_active e S).trans (mem_filter.mp hS).2

end UnitaryQFT.Encoding
