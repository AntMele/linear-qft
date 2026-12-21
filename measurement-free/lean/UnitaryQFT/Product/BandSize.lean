import UnitaryQFT.Product.BandAddress
import UnitaryQFT.Synthesis.SeedVoting

/-! The decoder and both uses of the gradient have linear cost in the
array size. The number of retained diagonals is fixed before we choose
the array. -/
noncomputable section
namespace UnitaryQFT.Product.Band
open Filter LinearQFT Cyclic.Fixed

def stepCharge (g C k m : ℕ) := (5*g+2000*C+150000)*k*m
def total (w d g C k m r : ℕ) :=
  finalCost w d m C
    (sharedCost m (initial w d m C k r + stepCharge g C k m) k r) k r + stepCharge g C k m
def rate (w g C : ℕ) := 150000000*(w+1)^2 + 100000*C + 100*g + 2000000

theorem cost_bound {k m r N : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : 0 < N)
    (h : k*m = 2*N) (hr : r ≤ 4*k) (w g C : ℕ) :
    total w (N+4) g C k m r ≤ rate w g C * N := by
  have hk' : k ≤ 2*N := (Nat.le_mul_of_pos_right _ hm).trans_eq h
  have hr' : m*r ≤ 8*N := by
    have := Nat.mul_le_mul_left m hr
    rw [show m*(4*k) = 4*(k*m) by ring,h] at this
    omega
  have h₁ : cost w (N+4) m (k+r) ≤ 48000000*(w+1)^2*N := by
    unfold cost
    rw [mul_add m k r,mul_comm m k,h]
    have hl := Nat.mul_le_mul_left (3000000*(w+1)^2)
      (show N+4+(2*N+m*r)+1 ≤ 16*N by omega)
    exact hl.trans_eq (by ring)
  have h₂ : (C*k+k+r+1)*(m+1) ≤ 4*(C+6)*N := by
    calc
      _ ≤ ((C+6)*k)*(2*m) := by
        rw [add_mul C 6 k]; exact Nat.mul_le_mul (by omega) (by omega)
      _ = 2*(C+6)*(k*m) := by ring
      _ = _ := by rw [h]; ring
  have h₃ : stepCharge g C k m = (5*g+2000*C+150000)*(2*N) := by
    rw [stepCharge,mul_assoc,h]
  unfold total finalCost sharedCost initial rate
  rw [h₃,show k*(371*m+8) = 371*(k*m)+8*k by ring,h]
  linarith only [h₁,h₂,hk',hr',Nat.zero_le ((w+1)^2*N),
    Nat.zero_le (C*N),Nat.zero_le (g*N),hn]

theorem error_bound (N u : ℕ) :
    1/(2:ℝ)^(N+4) + 2*(1/(2:ℝ)^(N+4)) ≤ 1/(2:ℝ)^(N/u+2) := by
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show N/u+2 ≤ N+2 by have := Nat.div_le_self N u; omega)))
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem room (N₀ : ℕ) : ∀ᶠ s : ℕ in atTop, ∀ k : ℕ,
    let p := 8*paperWidth s
    400*s ≤ p*k → N₀ ≤ p*k ∧ 0 < p*k ∧ 2*p ≤ k ∧ 2 ≤ k ∧
      20 ≤ Nat.clog 2 (Nat.clog 2 k) := by
  filter_upwards [paper_growth 512,width_large Readout.threshold,
    eventually_ge_atTop (N₀+1)] with s h ht hs
  intro k p hN
  have hp : 0 < p := by unfold p paperWidth; positivity
  have hu : p ≤ 16*(Nat.log 2 s+2)^4 := by
    have := (paper_width_bounds (show 1 ≤ s by omega)).2
    have hh := Nat.pow_le_pow_left this.1 4
    have hq := this.2.2.1
    unfold p
    omega
  have hl : 2*p ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ hp
    calc
      _ ≤ 2 * (16*(Nat.log 2 s+2)^4)^2 := by rw [show p*(2*p)=2*p^2 by ring]; gcongr
      _ = 512*(Nat.log 2 s+2)^8 := by ring
      _ ≤ 512*(Nat.log 2 s+2)^16 := by gcongr <;> omega
      _ ≤ _ := h.le.trans (by omega)
  have h' := Nat.clog_mono_right 2 (Nat.clog_mono_right 2
    (ht.trans (show p ≤ k by omega)))
  rw [Readout.threshold,Nat.clog_pow _ _ (by decide),Nat.clog_pow _ _ (by decide)] at h'
  exact ⟨by omega,by omega,hl,by omega,h'⟩

end UnitaryQFT.Product.Band
