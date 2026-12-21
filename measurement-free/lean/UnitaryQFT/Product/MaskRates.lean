import UnitaryQFT.Product.PaperSizes
import UnitaryQFT.Product.TransferMasked

/-! Fix the budget in y first. Its error rate determines how small a
budget we can afford in x. Both are constant fractions of the array. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open LinearQFT Finset Filter Represent
open scoped Classical

/-- Here dx and dy set the support budgets and u and v set the error
exponents. In particular, v must be independent of dx. -/
def Correlation (p k a j dx dy u v g : ℕ) : Prop :=
  let N := bits p a j (Coord k)
  let t := Transfer.dim (threshold k)
  ∃ (A : Double p k a j → Double p k a j → ℂ)
    (U : Sq (Double p k a j × Double p k a j)),
    Compiles U g ∧ (∀ x y, ‖A x y‖ ≤ 1) ∧ (∀ x y, ‖A x y - 1‖ ≤ 1/16) ∧
    (∀ y, ∑ i, ‖coeff (fun x => A x y) i‖ ≤ 1) ∧
    (∀ y, tail (Mask.sparse (2*p) _ (t/2) (((N/dx:ℕ):ℝ)/2)) (fun x => A x y) ≤
      1/(2:ℝ)^(N/u)) ∧
    (∀ x, ∑ i ∈ univ \ Mask.sparse (2*p) _ t ((N/dy:ℕ):ℝ), ‖coeff (A x) i‖^2 ≤
      1/(2:ℝ)^(N/v)) ∧
    (∀ x y, ‖U (x,y) (x,y) - wave x y * Residual.second A x y‖ ≤ 1/(2:ℝ)^(N/u))

def DyadicMask (k : ℕ) : Prop :=
  ∀ dy : ℕ, 0 < dy → ∃ v : ℕ, 0 < v ∧
    ∀ dx : ℕ, 0 < dx → ∃ u g : ℕ, 0 < u ∧
    ∀ᶠ s : ℕ in atTop, ∀ a j : ℕ,
      let p := 8*paperWidth s
      400*s ≤ bits p a j (Coord k) → bits p a j (Coord k) < 800*s →
      Correlation p k a j dx dy u v (g*s)

variable {s n L p d A e u v h : ℕ}

theorem mask_budget (hL : 0 < L) (hp : 16*L*h ≤ p) (hA : 16*L ≤ A)
    (he : 16*L ≤ e) (hs : 16*L ≤ s) (hn : 400*s ≤ p*d) :
    p*d/(8*L) + 2*(s/A+4+p*d/e+h*d) ≤ p*d/L := by
  rw [Nat.le_div_iff_mul_le hL]
  have h₁ := Nat.div_mul_le_self (p*d) (8*L)
  have h₂ := (Nat.mul_le_mul_left (s/A) hA).trans (Nat.div_mul_le_self s A)
  have h₃ := (Nat.mul_le_mul_left (p*d/e) he).trans (Nat.div_mul_le_self (p*d) e)
  have h₄ := Nat.mul_le_mul_right d hp
  nlinarith only [h₁,h₂,h₃,h₄,hs,hn]

theorem error_budget (hu : 0 < u) (hA : 16*u ≤ A) (he : 16*u ≤ e)
    (hs : 16*u ≤ s) (hn : 400*s ≤ n) : s/A+5+n/e ≤ n/u := by
  rw [Nat.le_div_iff_mul_le hu]
  have h₁ := (Nat.mul_le_mul_left (s/A) hA).trans (Nat.div_mul_le_self s A)
  have h₂ := (Nat.mul_le_mul_left (n/e) he).trans (Nat.div_mul_le_self n e)
  nlinarith only [h₁,h₂,hs,hn]

theorem width_large (t : ℕ) : ∀ᶠ s : ℕ in atTop, t ≤ 8*paperWidth s := by
  filter_upwards [eventually_ge_atTop (2^t : ℕ)] with s h
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have hs : 1 ≤ s := (show 1 ≤ (2:ℕ)^t from Nat.succ_le_of_lt (by positivity)).trans h
  obtain ⟨hl,_,hw,_⟩ := paper_width_bounds hs
  have h₁ := (Nat.le_self_pow (by decide : 4 ≠ 0) (logSize s)).trans hw
  omega

private theorem weaken {x : ℝ} {a b : ℕ} (h : x ≤ 1/(2:ℝ)^a) (hle : b ≤ a) :
    x ≤ 1/(2:ℝ)^b :=
  h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hle))

theorem from_correlation {k a j m g : ℕ} [NeZero p]
    (hp : m+1+1 = 2^p) (hw : 8*threshold k ≤ m+1)
    (hsize : 256 * positions (span a j) (Coord k) ≤ 2^p)
    (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (he : 16*(2*loss k + v) ≤ e)
    (hA : 16*(firstLoss k e + u + v) ≤ A) (hs : A ≤ s)
    (hw' : 16*firstLoss k e*Transfer.overhead (threshold k) ≤ p)
    (hn : 400*s ≤ bits p a j (Coord k))
    (h : Correlation p k a j (8*firstLoss k e) (8*(2*loss k)) u v (g*s)) :
    Masked m p k a j e (s/A) (g*s + 7000*bits p a j (Coord k) + 14) := by
  obtain ⟨B,U,hU,ha,hb,hm,hX,hY,hc⟩ := h
  have ht := loss_pos hk
  have hi : 2*loss k ≤ firstLoss k e := Nat.le_add_right _ _
  have hx := mask_budget (by omega : 0 < firstLoss k e) hw' (by omega : 16*firstLoss k e ≤ A)
    (by omega : 16*firstLoss k e ≤ A) (by omega) (s := s) (d := positions (span a j) (Coord k)) hn
  have hy := mask_budget (by omega : 0 < 2*loss k)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hi)).trans hw')
    (by omega : 16*(2*loss k) ≤ A) (by omega : 16*(2*loss k) ≤ e)
    (by omega) (s := s) (d := positions (span a j) (Coord k)) hn
  have h₁ := error_budget hu (by omega : 16*u ≤ A) (by omega : 16*u ≤ A) (by omega) (s := s) hn
  have h₂ := error_budget hv (by omega : 16*v ≤ A) (by omega : 16*v ≤ e) (by omega) (s := s) hn
  refine Transfer.masked_second hp hw hsize
    (rx := bits p a j (Coord k)/(8*firstLoss k e))
    (ry := bits p a j (Coord k)/(8*(2*loss k))) ?_ hy B ha hb hm
    (fun y => weaken (hX y) ((Nat.le_add_right _ _).trans h₁)) (fun x => weaken (hY x) (le_trans (Nat.add_le_add_right (by omega : s/A+4 ≤ s/A+5) _) h₂)) hU
    (fun x y => weaken (hc x y) (le_trans (by omega : s/A+3 ≤ s/A+5) ((Nat.le_add_right _ _).trans h₁)))
  refine le_trans ?_ hx
  unfold bits
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.le_add_right _ _) le_rfl))

end UnitaryQFT.Product.Cyclic.Fixed
