import LinearQFT.Workspace.Calls
import LinearQFT.Control.Controller

/-!
For the explicit family in Appendix C, building the table takes
O(log n polyloglog n) bit operations. Even allocating fresh storage for
each bit written during that computation fits the working space bound.
-/

namespace LinearQFT
open Filter Scaling Uniform Factory

theorem bits_tendsto : Tendsto bits atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_ge_atTop (2^k)] with n hn
  by_contra! h
  exact (bits_fit n).not_ge ((Nat.pow_le_pow_right (by decide) h.le).trans hn)

theorem graph_exponent (k : ℕ) : ∀ᶠ n in atTop, bits (bits n)^k ≤ bits n :=
  bits_tendsto.eventually (bits_pow_eventually k)

theorem Scaling.Sizes.shorter {n Q p m K : ℕ} (s : Sizes n Q p m K) :
    bits (m+2) ≤ (bits (K+2)+1)*bits (bits n) := by
  have he : m+2 ≤ (K+2)*bits n := by
    rw [add_mul]
    have := bits_pos n
    have := s.size
    omega
  refine ((bits_mono he).trans (bits_mul _ _)).trans ?_
  rw [add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (bits_pos _)) _

namespace Control.Header

variable (S : Setup) (E : Decoder.Explicit S.family) (d : ℕ)

def workFactor (K : ℕ) := E.factor * K * (bits (K+2)+1)^E.polyDegree

theorem graph_storage {n : ℕ} (hn : 0 < n) (he : bits (bits n)^E.polyDegree ≤ bits n) :
    (ofSetup S E d).work n ≤ workFactor S E (factor S d) * bits n^2 := by
  let K := factor S d
  let t := thresholdBits S d n
  let m := S.family.batch (S.family.pick t)
  have hs := integer_sizes S (layout d n hn)
  have hl : bits (m+2) ≤ (bits (K+2)+1)*bits (bits n) := hs.shorter
  have hm : m ≤ K*bits n := hs.size
  rw [work_eq]
  refine (E.graph_time t).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left E.factor hm)
    (Nat.pow_le_pow_left hl _)).trans ?_)
  rw [mul_pow]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans ?_
  unfold workFactor K
  exact le_of_eq (by ring)

end Control.Header
end LinearQFT
