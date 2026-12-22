import UnitaryQFT.PiTable.Divide

/-! The reciprocal and both final multiplications are charged at the same precision as the Newton iterations. -/
namespace UnitaryQFT.Preprocessing.PiTable
open Finset Fast Fast.Newton Exact.Run
open scoped Real

variable {a b d k n p r t x y i j s l u v w B D N : ℕ}

def execute (m : Multiplier) (n N D t : ℕ) : Charged ℕ :=
  let k := n+8
  let z := loop m k (scaled k D) (Newton.count k)
  let r := m z.out z.out
  let u := m N r.out
  ⟨u.out >>> shiftBy k D t,z.cost+r.cost+u.cost+6*scan (precision k)⟩

def divide (a N D t : ℕ) := execute (multiply (a+5)) (2^a) N D t

theorem execute_eq {m : Multiplier} (hm : Valid m (precision (n+8))) (hN : N ≤ D)
    (hD : D ≤ 2^n) (hd : D ≠ 0) : (execute m n N D t).out = raw n N D t := by
  let k := n+8
  let y := iterate k D
  have ha := normalized hD hd
  have hy : y ≤ 2*2^k := Accurate.bits ha (sequence_correct ha _)
  have hy' := hy.trans (limits k).1
  have hs : y*y ≤ 2^precision k :=
    (sq y).symm.le.trans ((Nat.pow_le_pow_left hy 2).trans (limits k).2.1)
  have ht := (hN.trans hD).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n ≤ precision k by unfold precision k; omega))
  simp only [execute,loop_correct hm ha]
  change ((m N (m y y).out).out >>> shiftBy k D t) = ((N*y^2) >>> shiftBy k D t)
  rw [hm _ hy' _ hy',hm _ ht _ hs,sq]

theorem divide_bound (hN : N ≤ D) (hD : D ≤ 2^(2^a)) (hd : D ≠ 0) (ht : t ≤ 2^a) :
    ((divide a N D t).out:ℝ) ≤ (N:ℝ)/D*2^t ∧
    (N:ℝ)/D*2^t ≤ ((divide a N D t).out:ℝ)+2 := by
  rw [divide,execute_eq ((multiply_valid _).mono (precision_le a)) hN hD hd]
  exact raw_bound hN hD hd ht

theorem execute_cost {m : Multiplier} (hm : Budget m B) (n N D t : ℕ) :
    (execute m n N D t).cost ≤ (Newton.count (n+8)+1)*(3*B+7*scan (precision (n+8))) := by
  unfold execute
  dsimp only
  refine (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (loop_budget hm ..) (hm ..)) (hm ..)) _).trans ?_
  ring_nf;omega

theorem divide_budget : ∃ C : ℕ, ∀ a N D t, (divide a N D t).cost ≤ C*time a 17 := by
  obtain ⟨A,hA⟩ := multiply_budget
  obtain ⟨C,hC⟩ := scan_bound
  refine ⟨8*(3*(A*factor 5 16)+7*(C*33)),fun a N D t => ?_⟩
  have hw : precision (2^a+8)+1 ≤ 33*time a 16 := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ (raise a (by decide : 0 ≤ 16)))
    simp only [time,pow_zero,mul_one]
    have hh := precision_le a
    rw [pow_add] at hh
    have : 0 < 2^a := by positivity
    omega
  have hh := (hC _).trans (Nat.mul_le_mul_left _ hw)
  have he : A*2^(a+5)*(a+5+1)^16 ≤ A*(factor 5 16*time a 16) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (shift a 5 16)
  refine (execute_cost (hA (a+5)) (2^a) N D t).trans ?_
  refine (Nat.mul_le_mul (count_bound a) (Nat.add_le_add (Nat.mul_le_mul_left _ he)
    (Nat.mul_le_mul_left _ hh))).trans_eq ?_
  unfold time; ring

end UnitaryQFT.Preprocessing.PiTable
