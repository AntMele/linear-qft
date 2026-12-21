import UnitaryQFT.Product.TransferMoment
import UnitaryQFT.Product.Flatten

/-! Appendix G.4. The number of active cyclic positions is at most
the number of active dyadic positions plus the translation errors.
A single dyadic bit is charged at most once in either argument. -/
noncomputable section
namespace UnitaryQFT.Product.Transfer
open LinearQFT Finset Cyclic
open scoped Classical
variable {M p D c n : ℕ} [NeZero M] {I C : Type} [Fintype I] [Fintype C]

def count (p D : ℕ) (v : ZMod M) :=
  ∑ j : Fin p, if M ≤ D * mag (2^j.val * v) then 1 else 0

def dyadicCount (D : ℕ) (u : Word (2*p)) :=
  ∑ j : Fin (2*p), if dim D ≤ Mask.near (2^j.val*u) then 1 else 0

theorem dyadicCount_eq (D : ℕ) (u : Word (2*p)) :
    dyadicCount D u =
      ∑ j : Fin p, ((if dim D ≤ Mask.near (2^j.val*u) then 1 else 0) +
        (if dim D ≤ Mask.near (2^(p+j.val)*u) then 1 else 0)) := by
  let f (j : ℕ) := if dim D ≤ Mask.near (2^j*u) then 1 else 0
  change (∑ j : Fin (2*p), f j.val) = ∑ j : Fin p, (f j.val + f (p+j.val))
  rw [Fin.sum_univ_eq_sum_range f,two_mul,sum_range_add,sum_add_distrib,
    Fin.sum_univ_eq_sum_range f,Fin.sum_univ_eq_sum_range (fun j => f (p+j))]

theorem single_cover (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {b : ℤ} (hb : |(b:ℝ)| ≤ M) (hc : c = 1 ∨ c = 2^p+1)
    (u : Word (2*p)) (v : ZMod M) :
    count p D v ≤ dyadicCount D u + (extra D u c b v).card := by
  rw [count,dyadicCount_eq,extra,card_filter,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split_ifs <;> try omega
  rename_i h h₁ h₂ h₃
  have ht := tone_small hp hD hw hb hc u j.isLt (lt_of_not_ge h₁) (lt_of_not_ge h₂)
  have hl := lower hD _ h
  have hu := norm_sub_le_norm_sub_add_norm_sub (ZMod.stdAddChar (2^j.val*v))
    (tone M u c b (2^j.val)) 1
  have he : 2/(D:ℝ) ≤ ‖ZMod.stdAddChar (2^j.val*v) - tone M u c b (2^j.val)‖ := by
    linarith [show 4/(D:ℝ) = 2*(2/D) by ring]
  rw [div_le_iff₀ (by positivity),mul_comm] at he
  exact False.elim (h₃ (by linarith))

theorem cover (hp : M+1 = 2^p) (hD : 0 < D) (hw : 8*D ≤ M)
    {b : I → ℤ} (hb : ∀ i, |(b i:ℝ)| ≤ M) (hc : c = 1 ∨ c = 2^p+1)
    (u : Grid (2^(2*p)) I) (v : Grid M I) :
    ∑ i, count p D (v i) ≤ Mask.weight (dim D) u +
      ∑ i, (extra D (u i) c (b i) (v i)).card := by
  rw [Mask.weight,Mask.active,card_filter,Fintype.sum_prod_type,← sum_add_distrib]
  exact sum_le_sum fun i _ => single_cover hp hD hw (hb i) hc (u i) (v i)

omit [NeZero M] in
theorem count_zmod [NeZero p] (v : ZMod M) :
    count p D v = ∑ j : ZMod p, if M ≤ D * mag (rot j v) then 1 else 0 := by
  refine Fintype.sum_equiv (ZMod.finEquiv p).toEquiv _ _ fun j => ?_
  cases p with
  | zero => exact Fin.elim0 j
  | succ p => rfl

omit [NeZero M] in
theorem cost_le [NeZero p] (x : C → ZMod M) :
    cost p D x ≤ ∑ i, count p D (x i) := by
  simp only [cost,card_filter,count_zmod]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  split_ifs with h
  · obtain ⟨i,hi⟩ := h
    exact le_trans (b := if M ≤ D * mag (rot j (x i)) then 1 else 0)
      (by rw [if_pos hi]) (single_le_sum (f:=fun i => if M ≤ D * mag (rot j (x i)) then 1 else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  · exact Nat.zero_le _

theorem in_support [NeZero p] (x : Grid M (Fin (positions n C))) {t : ℕ}
    (h : ∑ i, count p D (x i) ≤ t) : x ∈ support M p D n t C := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [four_cost]
  refine le_trans (sum_le_sum fun _ _ => cost_le _) ?_
  rw [← Equiv.sum_comp (enumeration n C).symm (fun i => count p D (x i))] at h
  simp only [Slice,Fintype.sum_prod_type] at h ⊢
  exact h

end UnitaryQFT.Product.Transfer
