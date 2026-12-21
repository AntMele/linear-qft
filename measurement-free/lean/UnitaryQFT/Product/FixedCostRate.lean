import UnitaryQFT.Product.FixedCost

/-! Scale the two truncation budgets by the actual number of input bits.
The degree parameter fixes the maximum joint budget. Decreasing only
the first budget makes the cost of the second truncation arbitrarily
small as a fraction of the bit count. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed

variable {a j k g p e u v t N : ℕ} {C : Type} [Fintype C]

/-- Number of bits in either array before the tests. -/
def bits (p a j : ℕ) (C : Type) [Fintype C] := p * positions (span a j) C

theorem bits_eq (p a j : ℕ) (C : Type) [Fintype C] :
    bits p a j C = 4*Fintype.card C*(span a j*p) := by
  unfold bits positions
  ring

/-- Reciprocal of the guaranteed density, uniform in the mixing allowance
up to k². The coordinate alphabet has size (2k)^10. -/
def loss (k : ℕ) := 4*(2*k)^10*density k (k^2)

theorem loss_pos (hk : 0 < k) : 0 < loss k := by
  unfold loss density Net.penalty
  positivity

theorem rate (hk : 0 < k) (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (hj : 4*a*p < 2^j) (ht : t ≤ bits p a j C / loss k) :
    t < 4^j ∧ density k g * t ≤ span a j * p := by
  have he : span a j*p < 4^j := by
    calc
      _ = 4*a*p*2^j := by unfold span half; ring
      _ < 2^j*2^j := Nat.mul_lt_mul_of_pos_right hj (by positivity)
      _ = _ := by rw [← mul_pow]; rfl
  have hl : 0 < density k (k^2) := by unfold density Net.penalty; positivity
  have hc' : 0 < 4*Fintype.card C := by rw [hc]; positivity
  rw [bits_eq,loss,← hc,Nat.mul_div_mul_left _ _ hc'] at ht
  have hd : density k g ≤ density k (k^2) := by
    unfold density Net.penalty
    gcongr
  exact ⟨lt_of_le_of_lt (ht.trans (Nat.div_le_self _ _)) he,
    (Nat.mul_le_mul_right _ hd).trans (by rw [mul_comm];exact (Nat.le_div_iff_mul_le hl).mp ht)⟩

/-- The depth hypothesis follows from a lower bound on array size. -/
theorem depth (h : 4*Fintype.card C*(4*a*p)^2 < bits p a j C) :
    4*a*p < 2^j := by
  by_contra! hle
  apply h.not_ge
  rw [bits_eq,show span a j*p = 4*a*p*2^j by unfold span half; ring,sq]
  gcongr

/-- A direct choice of the exponent in the support count. -/
def base (N e : ℕ) := 2*N/(8*e) + 1

theorem base_bound (he : 0 < e) (p a j : ℕ) (C : Type) [Fintype C] :
    4*span a j*p*(Fintype.card C*2) ≤ base (bits p a j C) e * (8*e) := by
  rw [show 4*span a j*p*(Fintype.card C*2) = 2*bits p a j C by rw [bits_eq];ring]
  exact ((Nat.div_lt_iff_lt_mul (show 0 < 8*e by positivity)).mp
    (Nat.lt_succ_self _)).le

/-- If the second tail allows N/e extra bits of precision, allocate
at most N/(32 e² |C|) active positions to the first tail. -/
theorem depthCost_bound (he : 0 < e) (hn : 4*e ≤ N)
    (hu : 32*e^2*Fintype.card C*u ≤ N) :
    depthCost C (base N e) (8*e) u ≤ N/e := by
  have hd : base N e*(8*e) ≤ 2*N+8*e := by
    rw [base,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  rw [Nat.le_div_iff_mul_le he,depthCost]
  nlinarith only [hd,hu,hn]

/-- The second budget depends only on the degree. The first can then
decrease independently to accommodate any second-axis precision loss. -/
def firstLoss (k e : ℕ) := 2*loss k + 32*e^2*(2*k)^10

theorem budgets (hk : 0 < k) (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (hj : 4*a*p < 2^j) (he : 0 < e) (hn : 4*e ≤ bits p a j C)
    (hu : u ≤ bits p a j C / firstLoss k e)
    (hv : v ≤ bits p a j C / (2*loss k)) :
    u+v < 4^j ∧ density k g * (u+v) ≤ span a j * p ∧
    4*span a j*p*(Fintype.card C*2) ≤ base (bits p a j C) e * (8*e) ∧
    depthCost C (base (bits p a j C) e) (8*e) u ≤ bits p a j C/e := by
  have hl := loss_pos hk
  unfold firstLoss at hu
  rw [Nat.le_div_iff_mul_le (by positivity),mul_add,mul_comm u (32*_ * _)] at hu
  rw [Nat.le_div_iff_mul_le (by positivity)] at hv
  obtain ⟨ht,hs⟩ := rate hk hg hc hj (t := u+v) (by
    rw [Nat.le_div_iff_mul_le hl]
    nlinarith only [hu,hv,Nat.zero_le (32*e^2*(2*k)^10*u)])
  exact ⟨ht,hs,base_bound he _ _ _ _,depthCost_bound he hn (by rw [hc];omega)⟩

variable {s q : ℕ}

/-- Choose the first depth for which there are at least 100s/p
retained pairs. Doubling at each level bounds the array by 800s bits. -/
theorem dimensions (ha : 0 < a) (hp : 0 < p) (hc : 0 < Fintype.card C)
    (hs : 4*Fintype.card C*(4*a*p)^2 < 400*s) (hm : 2400*s ≤ p*2^p) :
    ∃ j : ℕ, 400*s ≤ bits p a j C ∧ bits p a j C < 800*s ∧
      4*a*p < 2^j ∧ 4*columns (span a j) C ≤ 2^p := by
  have hbase : bits p a 0 C < 400*s := by
    refine lt_of_le_of_lt ?_ hs
    rw [bits_eq,show span a 0 = 4*a by simp [span,half];ring]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)
  have ex : ∃ j : ℕ, 400*s ≤ bits p a j C := by
    refine ⟨400*s,?_⟩
    rw [bits_eq,show span a (400*s)*p = 4*a*p*2^(400*s) by unfold span half;ring]
    exact (Nat.lt_two_pow_self (n:=400*s)).le.trans
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  let j := Nat.find ex
  have hj : 400*s ≤ bits p a j C := Nat.find_spec ex
  have hi : bits p a j C < 800*s := by
    have hj0 : 0 < j := Nat.pos_of_ne_zero (fun he => by rw [he] at hj;omega)
    have hprev : bits p a (j-1) C < 400*s := lt_of_not_ge (Nat.find_min ex (show j-1 < j by omega))
    have step : bits p a j C = 2*bits p a (j-1) C := by
      conv_lhs => rw [← Nat.sub_add_cancel hj0]
      rw [bits_eq,bits_eq,twice]
      ring
    omega
  refine ⟨j,hj,hi,depth (hs.trans_le hj),Nat.le_of_mul_le_mul_left ?_ hp⟩
  rw [show p*(4*columns (span a j) C) = 3*bits p a j C by unfold columns bits positions;ring]
  omega

theorem enough_pairs (hp : p ≤ 8*q) (hps : p ≤ s) (hpos : 0 < p)
    (hb : 400*s ≤ bits p a j C) :
    9 * ((s+q-1)/q) ≤ span a j * Fintype.card C := by
  have hn := (Nat.div_mul_le_self (s+q-1) q).trans (Nat.sub_le _ _)
  rw [bits_eq] at hb
  apply Nat.le_of_mul_le_mul_left _ hpos
  have hpre : ((s+q-1)/q-1)*q ≤ s := by
    rw [Nat.sub_mul,one_mul]
    omega
  have ht := Nat.mul_le_mul_left ((s+q-1)/q-1) hp
  rw [← mul_assoc,mul_comm _ 8,mul_assoc] at ht
  have ht' := ht.trans (Nat.mul_le_mul_left 8 hpre)
  rw [Nat.sub_mul,one_mul] at ht'
  have h' : (s+q-1)/q * p ≤ 8*s+p := by omega
  nlinarith only [h',hps,hb]

end UnitaryQFT.Product.Cyclic.Fixed
