import HexagonV2.Gates.Layers
import UnitaryQFT.Classical.Cost

/-!
# How many wires must a shallow list address?

A legal layer contains at most one gate per wire. Thus a list of
linear size and polylogarithmic depth already requires polynomially
many wires. Its fixed-length wire addresses have logarithmic length
even when the precision parameter is much larger than the input.
-/

namespace HexagonV2
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C K L N : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

private def first : Gate w → Fin w
  | .H i | .T i | .CNOT i _ _ => i

private theorem first_mem (g : Gate w) : first g ∈ touches g := by
  cases g <;> simp [first,touches]

theorem Legal.capacity {l : List (Gate w)} (hl : Legal l) : l.length ≤ w := by
  have hn : (l.map first).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ hl
    intro g h hgh he
    exact disjoint_left.mp hgh (first_mem g) (he.symm ▸ first_mem h)
  simpa using hn.length_le_card

theorem Scheduled.capacity {l : List (Gate w)} (hl : Scheduled l d) :
    l.length ≤ d*w := by
  obtain ⟨ls,rfl,hleg,hd⟩ := hl
  apply le_trans _ (Nat.mul_le_mul_right w hd)
  clear hd
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => hleg x (by simp [hx])))
      (hleg l (by simp)).capacity

namespace Printing

private theorem double_digits (w : ℕ) : digits (w^2) ≤ 2*digits w := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [two_mul (digits w),pow_add,← sq]
  have h : 2*w ≤ 2^digits w := Nat.le_pow_clog (by decide) _
  exact le_trans (by nlinarith : 2*w^2 ≤ (2*w)^2) (Nat.pow_le_pow_left h 2)

/-- The constant is uniform in the precision and in the choice of circuit.
This proof only uses the lower bound on size and the upper bound on depth. -/
theorem address_bound (C d : ℕ) :
    ∃ B : ℕ, ∀ {N w : ℕ}, 0 < N → N ≤ C * digits N ^ d * w →
      digits N ≤ B * digits w := by
  obtain ⟨K,hK⟩ := poly_digits (d*2)
  refine ⟨(C^2*K+1)*2,?_⟩
  intro N w hN hw
  have hw' : 0 < w := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hw; omega
  have hs : N ≤ (C^2*K)*w^2 := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc
      N*N ≤ (C*digits N^d*w)^2 := by rw [← sq]; exact Nat.pow_le_pow_left hw _
      _ = C^2 * digits N^(d*2) * w^2 := by rw [mul_pow,mul_pow,pow_mul]
      _ ≤ C^2 * (K*N) * w^2 := by gcongr; exact hK N hN
      _ = C^2*K*w^2*N := by ring
  exact (digits_scale (by positivity) hs).trans
    ((Nat.mul_le_mul_left _ (double_digits w)).trans_eq (mul_assoc _ _ _).symm)

end Printing
end HexagonV2
