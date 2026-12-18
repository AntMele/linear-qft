import LinearQFT.Classical.Batch
import LinearQFT.Scaling.Quantum

/-!
For the application in Section V the graph cost is polylogarithmic in n,
while the batch work takes at most a constant times n times the bit length
of the bit length of n.
-/

namespace LinearQFT.Scaling
open Decoder Factory DecodeRAM Filter

variable {A : Family} {n Q p m K : ℕ}

theorem bits_self {x : ℕ} (h : 0 < x) : bits x ≤ x :=
  bits_le h (Nat.lt_two_pow_self)

def labelFactor (K : ℕ) := bits (K^2 + 2) + 3

theorem Sizes.label_length (s : Sizes n Q p m K) :
    bits (m*p+2) ≤ labelFactor K * bits (bits n) := by
  have hw := bits_one n
  have hh : m*p+2 ≤ (K^2 + 2)*bits n^2 := by nlinarith [s.mp]
  have hl := (bits_mono hh).trans (bits_mul _ _)
  have he := bits_pow (bits n) 2
  unfold labelFactor
  have hu := Nat.le_mul_of_pos_right (bits (K^2 + 2)) (bits_pos (bits n))
  nlinarith [bits_pos (bits n)]

theorem Sizes.graph_length (s : Sizes n Q p m K) :
    bits (m+2) ≤ (K+2)*bits n := by
  refine (bits_self (by omega : 0 < m+2)).trans ?_
  rw [add_mul]
  have hw := bits_pos n
  have := s.size
  omega

variable (E : Explicit A)

def graphFactor (K : ℕ) := E.factor * K * (K+2)^E.polyDegree

def classicalFactor (K : ℕ) :=
  graphFactor E K + 2*decodeFactor A.d A.D*(6+K^2)*labelFactor K

theorem graph_small (s : Sizes n Q p m K) (hn : bits n^(E.polyDegree+1) ≤ n) :
    E.factor * m * bits (m+2)^E.polyDegree ≤ graphFactor E K * n := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left E.factor s.size)
    (Nat.pow_le_pow_left s.graph_length E.polyDegree)).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left (graphFactor E K) hn)
  unfold graphFactor
  rw [mul_pow,pow_succ]
  exact le_of_eq (by ring)

theorem factory_small (s : Sizes n Q p m K) (h2 : bits n ^ 2 ≤ n)
    (hn : bits n^(E.polyDegree+1) ≤ n) :
    E.factoryCharge Q p m ≤ classicalFactor E K * n * bits (bits n) := by
  refine (Nat.add_le_add (graph_small E s hn)
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (s.allCopies h2)) s.label_length)).trans ?_
  rw [classicalFactor,add_mul (graphFactor E K),add_mul (graphFactor E K * n)]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (bits_pos _)) (le_of_eq (by ring))

theorem decoding_time {t : ℕ} (s : Sizes n Q p (A.batch (A.pick t)) K)
    (h2 : bits n ^ 2 ≤ n) (hn : bits n^(E.polyDegree+1) ≤ n) :
    E.factoryTime Q p t ≤ classicalFactor E K * n * bits (bits n) :=
  (factory_time E _ _ _ s.positive).trans (factory_small E s h2 hn)

end LinearQFT.Scaling
