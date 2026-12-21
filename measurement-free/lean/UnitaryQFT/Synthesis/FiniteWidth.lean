import UnitaryQFT.Synthesis.CircuitBounds

/-! A finite-width estimate for the actual gate alphabet. At a given
precision only the product phases up to the largest block size occur.
We can therefore track the extra factors in a direct implementation
without assuming either of the two linear circuit bounds. -/
noncomputable section
namespace UnitaryQFT.FiniteWidth
open LinearQFT Dyadic
variable {n m b x y K g D r : ℕ} {ε : ℝ}

/-- The extra factor from scanning all positions at every voting scale. -/
def scans (x : ℕ) := 1 + Nat.clog 2 (Nat.clog 2 x)

theorem scans_le (x : ℕ) : scans x ≤ 1 + x := by
  have h (y : ℕ) : Nat.clog 2 y ≤ y :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  exact Nat.add_le_add_left ((h _).trans (h x)) _

theorem scans_mul (x y : ℕ) : scans (x*y) ≤ (1 + Nat.clog 2 x) * scans y := by
  let a := Nat.clog 2 x
  let b := Nat.clog 2 y
  have h : Nat.clog 2 (x*y) ≤ a+b := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2),pow_add]
    exact Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) (Nat.le_pow_clog (by decide) _)
  have he : a+b ≤ 2^(a + Nat.clog 2 b) := by
    rw [pow_add]
    have ha : a+1 ≤ 2^a := Nat.lt_two_pow_self
    have hb := Nat.le_pow_clog (by decide : 1 < 2) b
    have hp : 1 ≤ 2^Nat.clog 2 b := one_le_pow₀ (by decide)
    nlinarith
  have hc := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (h.trans he)
  change 1 + Nat.clog 2 (Nat.clog 2 (x*y)) ≤ (1+a) * (1+Nat.clog 2 b)
  nlinarith

/-- All sizes below this fixed threshold can be handled by padding. -/
def Large (K : ℕ) := 6 ≤ K ∧ 2^(Readout.threshold+16) ≤ K

theorem enough : ∃ K : ℕ, Large K :=
  ⟨6+2^(Readout.threshold+16), Nat.le_add_right _ _, Nat.le_add_left _ _⟩

def budget (g x : ℕ) := directCost (6*(141810000*scans x)+5*g+24) g

theorem at_width (hK : Large K) (hn : 0 < n) (hm : 1/(2:ℝ)^m ≤ ε)
    (h : LocalPhaseBound (20*K*bits n m) g) :
    Target n m K (budget g (20*K*bits n m)) ε := by
  apply reduction_at _ (lt_of_lt_of_le (by decide : 0 < 6) hK.1) hn hm
  rintro _ k ⟨p,rfl⟩ hsize hmax
  have hmin : K ≤ 2^p := (Nat.le_mul_of_pos_right _ (Nat.succ_pos k)).trans hsize
  have hp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hK.2.trans hmin)
  have hp' : 16 ≤ p := (Nat.le_add_left 16 _).trans hp
  have hlocal : LocalPhaseBound (2^p) g := fun s hs hle => h s hs (hle.trans hmax)
  have hr : pairIndex p + 1 ≤ 20*K*bits n m := by
    refine le_trans ?_ hmax
    unfold pairIndex
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le p (exponent p+1))
    have hh : 1 ≤ 2^p := one_le_pow₀ (by decide)
    omega
  have her : Erases (wordWidth p) (pairIndex p+1) ((141810000*scans (20*K*bits n m))*2^p) := by
    obtain ⟨U,hu,herr⟩ := Readout.direct_erasure ((Nat.le_add_right _ 16).trans hp)
    refine ⟨U,hu.mono (Nat.mul_le_mul_right _ ?_),herr⟩
    have := Nat.clog_mono_right 2 (Nat.clog_mono_right 2 hr)
    unfold scans
    omega
  obtain ⟨X,hx,hβ⟩ := overlap_at_power hp' hlocal her
  have hk := (Nat.mul_le_mul_right _ hK.1).trans hsize
  exact short_at_power hx hβ (hlocal.block (by omega) le_rfl) (by omega)


/-- Both transforms with an extra factor f(b), for b the chosen
precision plus the bits needed to address the input wires. -/
def Resources (f : ℕ → ℕ) :=
  ∃ C : ℕ, ∀ n m : ℕ, 0 < n → ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
    Both n ε (C*f (bits n m)*(n+m)) (C*f (bits n m)*bits n m)

private theorem scale_cost {G : ℕ} (h : Target n m K G ε) (hn : 0 < n)
    (hr : 1 ≤ r) (hg : G ≤ D*r) :
    let C := 360 * gateFactor K D + 2 * workFactor K D + 1
    Both n ε (C*r*(n+m)) (C*r*bits n m) := by
  intro C
  have hp := (bit_range hn m).1
  have ha : G+1 ≤ (D+1)*r := by rw [add_mul]; omega
  have h₁ : gateFactor K G ≤ gateFactor K D * r := by
    unfold gateFactor
    nlinarith [Nat.mul_le_mul_right (4+20*K) ha]
  have h₂ : workFactor K G ≤ workFactor K D * r := by
    unfold workFactor
    nlinarith [Nat.mul_le_mul_right (20*K) ha]
  have hcost : 360*gateFactor K G*(n+m) ≤ C*r*(n+m) := by
    apply Nat.mul_le_mul_right
    unfold C
    nlinarith
  have hw : 2*workFactor K G*bits n m+1 ≤ C*r*bits n m := by
    have hc : 2*workFactor K G+1 ≤ C*r := by unfold C; nlinarith
    have hh := Nat.mul_le_mul_right (bits n m) hc
    rw [add_mul,one_mul] at hh
    omega
  exact ⟨h.both.1.mono hcost hw,h.both.2.mono hcost hw⟩

theorem sufficient (hK : Large K) (f : ℕ → ℕ)
    (h : ∀ b : ℕ, 1 ≤ b → ∃ g, LocalPhaseBound (20*K*b) g ∧
      g + scans (20*K*b) ≤ D*f b) : Resources f := by
  let c := 1000000000000 * D
  refine ⟨360 * gateFactor K c + 2 * workFactor K c + 1,?_⟩
  intro n m hn ε hm
  obtain ⟨g,hg,hc⟩ := h _ (bit_range hn m).1
  have hs : 1 ≤ scans (20*K*bits n m) := Nat.le_add_right _ _
  have hr : 1 ≤ f (bits n m) := by
    by_contra! h
    rw [show f (bits n m) = 0 by omega, mul_zero] at hc
    omega
  apply scale_cost (at_width hK hn hm hg) hn hr
  unfold c budget directCost
  rw [Nat.mul_assoc 1000000000000]
  omega

/-- With a linear product phase the only extra factor left in this
implementation is the number of voting scales. -/
theorem of_product (h : ProductPhaseBound g) : Resources scans := by
  obtain ⟨K,hK⟩ := enough
  apply sufficient (D:=g+(1+Nat.clog 2 (20*K))) hK
  intro b _
  refine ⟨g,h.localize _,?_⟩
  rw [add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by unfold scans;omega)) (scans_mul _ _)

end UnitaryQFT.FiniteWidth
