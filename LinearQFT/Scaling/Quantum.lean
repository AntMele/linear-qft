import LinearQFT.Scaling.Parameters
import LinearQFT.Circuit.Precision
import LinearQFT.Bounds.Lower

/-!
Worst-branch resource bounds in Section V, with explicit constants that
can depend on the fixed family and the degree of the accuracy target.
-/

noncomputable section
namespace LinearQFT.Scaling
open Factory Blocks Circuit Filter

variable {n d p Q m b L : ℕ} {ε : ℝ}

/-- The degree, bandwidth and graph parameters are fixed as n grows. -/
def factor (S : Setup) (d : ℕ) := 2*(d+8)+batchFactor S d

structure Sizes (n Q p m K : ℕ) : Prop where
  positive : 0 < p
  batch : 0 < m
  useful : n ≤ p*Q
  total : Q*p ≤ 6*n
  width : p ≤ K*bits n
  size : m ≤ K*bits n

theorem sizes (S : Setup) (h : Accuracy n d ε) (s : Layout (Blocks.width n (ε/8)) n L) :
    let b := Blocks.width n (ε/8)
    Sizes n (copies L) (2*b) (batchSize S b L ε) (factor S d) := by
  obtain ⟨hl,hn,hb,_⟩ := s.dimensions
  have he := resources s (width_le n _)
  have hp := width_bound hn h
  have hm := batch_bound S hn h (by omega) he.2.2
  refine ⟨by omega, Nat.mul_pos (by decide : 0 < 4) (S.rows_pos _ _ _),
    he.1, he.2.1, ?_, ?_⟩
  · rw [factor,add_mul,mul_assoc]
    omega
  · rw [factor,add_mul]
    exact hm.trans (Nat.le_add_left _ _)

namespace Sizes

variable {K : ℕ}

theorem mp (s : Sizes n Q p m K) : m*p ≤ K^2*(bits n)^2 := by
  rw [← mul_pow, sq]
  exact Nat.mul_le_mul s.size s.width

theorem mpp (s : Sizes n Q p m K) : m*p^2 ≤ K^3*(bits n)^3 := by
  rw [← mul_pow, pow_succ' _ 2]
  exact Nat.mul_le_mul s.size (Nat.pow_le_pow_left s.width _)

theorem mp_linear (s : Sizes n Q p m K) (hn : bits n ^ 2 ≤ n) : m*p ≤ K^2*n :=
  s.mp.trans (Nat.mul_le_mul_left _ hn)

theorem allCopies (s : Sizes n Q p m K) (hn : bits n ^ 2 ≤ n) :
    (Q+m)*p ≤ (6+K^2)*n := by
  rw [add_mul,add_mul]
  exact Nat.add_le_add s.total (s.mp_linear hn)

theorem live (s : Sizes n Q p m K) : peak m p ≤ (3*K^2+3*K)*(bits n)^2 := by
  have hp := s.width.trans (Nat.mul_le_mul_left K
    (Nat.le_self_pow (by decide : 2 ≠ 0) (bits n)))
  rw [peak, add_mul, mul_assoc, mul_assoc, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left 3 s.mp) (Nat.mul_le_mul_left 3 hp)

theorem coins (s : Sizes n Q p m K) (hn : bits n ^ 2 ≤ n) :
    randomBits Q m p ≤ (24+2*K^2)*n := by
  rw [randomBits]
  have := s.mp_linear hn
  nlinarith [s.total]

theorem gates (s : Sizes n Q p m K) (hn : bits n ^ 2 ≤ n) (hn' : bits n ^ 3 ≤ n)
    (w D : ℕ) :
    factoryGates w D Q m p ≤ (costFactor w D*(6+K^2)+6*K^3)*n := by
  have hm := s.mpp.trans (Nat.mul_le_mul_left _ hn')
  rw [factoryGates, add_mul _ _ n, mul_assoc, mul_assoc, mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (s.allCopies hn)) (Nat.mul_le_mul_left _ hm)

end Sizes

def gateFactor (S : Setup) (d : ℕ) :=
  costFactor S.band S.family.d*(6+(factor S d)^2)+6*(factor S d)^3+3

def spaceFactor (S : Setup) (d : ℕ) := 3*(factor S d)^2+3*factor S d
def coinFactor (S : Setup) (d : ℕ) := 24+2*(factor S d)^2

theorem scaled_program (S : Setup) (h : Accuracy n d ε) (hn : 0 < n)
    (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    Program ((factor S d+1)*bits n) (algorithm S n ε hn h.1 h.2.1.le)
      (gateFactor S d*n) (n+spaceFactor S d*bits n^2) (coinFactor S d*n) := by
  have hs := sizes S h (chosenLayout n ε hn h.1 h.2.1.le).2
  have hc := (finite_quantum S hn h.1 h.2.1.le).2.2
  rw [← show (chosenLayout n ε hn h.1 h.2.1.le).1 =
      blocks n (Blocks.width n (ε/8)) from (chosenLayout n ε hn h.1 h.2.1.le).2.count] at hc
  have hg := hs.gates h2 h3 S.band S.family.d
  have ha := hs.live
  have hr := hs.coins h2
  have hw := hs.width
  have hP : 2*Blocks.width n (ε/8)+1 ≤ (factor S d+1)*bits n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add hw (bits_one _)
  exact (hc.precision hP).mono (by rw [gateFactor,add_mul]; exact Nat.add_le_add_right hg _)
    (Nat.add_le_add_left ha _) hr

end LinearQFT.Scaling
