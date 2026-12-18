import LinearQFT.Circuit.Parallel
import LinearQFT.Factory.Fresh

/-! Elementary gate counts for Figure 3 and the initial checks in Figure 4. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Resource Finset Factory

variable {P p w i j : ℕ}

theorem weight_factor (x y : Word p) (i j : ℕ) :
    χ (weight x y (i,j) : Word p) = both ((2:Word p)^(i+j)) (bit x i) (bit y j) := by
  rw [weight_pow, digit_if, digit_if]
  unfold bit
  cases x.val.testBit i <;> cases y.val.testBit j <;> simp [both]

theorem weight_cost (hp : p+1 ≤ P) (hi : i < p) (hj : j < p) :
    Phase P (fun z : Pair p => χ (weight z.1 z.2 (i,j) : Word p)) 5 0 := by
  have hc := controlled_on (A := Pair p) (Sum.inl (⟨i,hi⟩ : Fin p)) (Sum.inr (⟨j,hj⟩ : Fin p))
    (by simp) ((2:Word p)^(i+j)) hp
  exact hc.change (fun z => (weight_factor z.1 z.2 i j).symm)

theorem band_cost (hp : p+1 ≤ P) (w : ℕ) :
    Phase P (fun z : Pair p => χ (band w z.1 z.2 : Word p)) (5*(p*w)) 0 := by
  have hc (z : ℕ × ℕ) (hz : z ∈ kept p w) :
      Phase P (fun r : Pair p => χ (weight r.1 r.2 z : Word p)) 5 0 := by
    simp only [kept, grid, mem_filter, mem_product, mem_range] at hz
    exact weight_cost hp hz.1.1 hz.1.2
  have ht := Phase.prod (kept p w) (fun z (r : Pair p) => χ (weight r.1 r.2 z : Word p)) hc
  refine (ht.mono ?_ le_rfl).change ?_
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ (kept_card _ _)
  · intro r; simp only [band, Nat.cast_sum, χ_sum]

theorem raw_cost (hp : p+1 ≤ P) (w : ℕ) :
    Ready P (raw p w) ((5*w+2)*p) 0 := by
  have hc := ((plus_cost p).pair (plus_cost p)).thenGate (band_cost hp w).gate
  have he : diagonal (fun z : Pair p => χ (band w z.1 z.2 : Word p)) *ᵥ
      pairKet (plus p) (plus p) = raw p w := by
    funext z
    rw [diag_vec]
    simp only [plus, pairKet, raw, sc_mul, invM, mul_comm]
  rw [he] at hc
  exact hc.mono (by nlinarith) le_rfl

theorem choi_cost (hp : p+1 ≤ P) : Ready P (choi p) ((5*p+2)*p) 0 := by
  simpa only [raw_perfect (le_refl p)] using raw_cost hp p

theorem clean_cost (hp : p+1 ≤ P) (m : ℕ) :
    Ready P (clean p m) (m*((5*p+2)*p)) 0 :=
  Ready.array (fun _ => choi p) (fun _ => choi_cost hp)

theorem seeds_cost (hp : p+1 ≤ P) (h : ℕ) :
    Ready P (seeds p h) ((2*h)*((5*p+2)*p)) 0 := by
  rw [two_mul, add_mul]
  exact (clean_cost hp h).pair (clean_cost hp h)

theorem random_cost (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (w : ℕ) (z : Pair p) :
    Ready P (randomCopy p w z) ((5*w+96)*p) (p+1) :=
  ((raw_cost hp w).thenGate (twirl_cost h3 (by omega) z)).mono (by nlinarith) (by omega)

theorem fresh_cost {m : ℕ} (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p)
    (w : ℕ) (z : Wires p m) :
    Ready P (fresh w z) (m*((5*w+96)*p)) (p+1) :=
  Ready.array _ (fun i => random_cost h3 hp h1 w (z i))

theorem repair_cost {m : ℕ} (h3 : 3 ≤ P) (hp : p ≤ P) (l : Batch p m) :
    Gates P (repair l) (m*(46*p+1)) (p+1) :=
  Gates.array _ (fun i => correct_cost h3 hp (l i))

end LinearQFT.Circuit
