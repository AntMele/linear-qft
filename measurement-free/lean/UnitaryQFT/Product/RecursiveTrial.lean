import UnitaryQFT.Product.Flatten

/-! Plug the entire test tree into the cyclic circuit. Each individual
tail is estimated before testing. The second tail must pay the logarithm
of the first support size in additional bits. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts
open scoped Classical
variable {m p D n a j u v k g h d l s L B c b r : ℕ} [NeZero p] {C : Type} [Fintype C]
  [DecidableEq C]

theorem tail_budget (l : ℕ) {z i : ℕ} (hi : i ≤ 2^z) :
    1/(2:ℝ)^(l+3) + 1/2^(l+3) + 2*(1/2^(l+3)+(i:ℝ)*(1/2^(l+3+z))) ≤ 1/2^l := by
  have he : (i:ℝ) ≤ 2^z := by exact_mod_cast hi
  have hh : (i:ℝ)*(1/2^(l+3+z)) ≤ 1/2^(l+3) := by
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (1:ℝ)/2^(l+3+z))).trans
    rw [pow_add]
    exact le_of_eq (by field_simp)
  have heq : (1:ℝ)/2^l = 8*(1/2^(l+3)) := by rw [pow_add]; field_simp; ring
  linarith only [hh,heq,show 0 ≤ (1:ℝ)/2^(l+3) by positivity]

def depthCost (C : Type) [Fintype C] (d h u : ℕ) := d+h*(u*(Fintype.card C*2))

/-- The arithmetic premise is for the explicit map from the chosen
matching and port tables. Neither its orthogonality nor the screening
of any nonconstant Fourier term is a premise. -/
def recursive_trial (hp : m+1+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (G : ∀ i : ℕ, Net p (2^k) (Fin i) C) (ha : 0 < a) (hm : localTests (m+1) a g G)
    (ht : u+v < 4^j) (hs : density k g * (u+v) ≤ span a j * p)
    (hj : 4*columns (span a j) C ≤ 2^p)
    (hh : 0 < h) (hd : 4*span a j*p*(Fintype.card C * 2) ≤ d*h)
    (x y : Shift s → Grid (m+1) (Fin (span a j) × C))
    (R : Grid (m+1) (Fin (positions (span a j) C)) →
         Grid (m+1) (Fin (positions (span a j) C)) → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (hr : ∀ x y, ‖R x y - 1‖ ≤ 1/4)
    (hS : ∀ y, tail (support (m+1) p (threshold k) (span a j) u C) (fun z => R z y) ≤
        1/(2:ℝ)^(l+3))
    (hT : ∀ x, tail (support (m+1) p (threshold k) (span a j) v C) (R x) ≤
        1/(2:ℝ)^(l+3+depthCost C d h u))
    (f : Grid (m+1) (Fin (positions (span a j) C)) →
         Grid (m+1) (Fin (positions (span a j) C)) → Word B)
    (e : Word (p*columns (span a j) C) ≃ (Fin (columns (span a j) C) → Word p))
    (arith : let F := flat (m+1) a j G
             Computes (address (residues (m+1) e) (substituted F.Aᵀ F.Bᵀ
               (fun z => F.Uᵀ *ᵥ x z) (fun z => F.Vᵀ *ᵥ y z) f)) c)
    {U : Sq (Word B)} (hu : Compiles U b)
    (hcore : ∀ x y, ‖U (f x y) (f x y) - wave x y * R x y‖ ≤ 1/(2:ℝ)^(l+3))
    {Z : Sq (Shift s)} (hz : Compiles Z r)
    (hcor : ∀ z, ‖Z z z * wave (x z) (y z) - χ (z.1*z.2)‖ ≤ 1/(2:ℝ)^(l+3))
    (size : r+averageCost b c B (p*columns (span a j) C) ≤ L) :
    Trial s l L := by
  have hD : 4 ≤ threshold k := by
    exact (show 4 ≤ 2^k from (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2 ≤ k by omega))).trans (Nat.le_self_pow (by decide) _)
  have hsupp := support_size (t := u) hp hD hh hd
  exact Check.trial (flat (m+1) a j G) hp hj x y
    (flat_kills hp hk hb hg hc G ha hm ht hs)
    (support_weight (M := m+1) (p := p) (D := threshold k)
      (n := span a j) (C := C) (u := u) (v := v))
    R hR hr hS hT f e arith hu hcore hz hcor size (tail_budget l hsupp)

end UnitaryQFT.Product.Cyclic
