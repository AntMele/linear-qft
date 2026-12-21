import UnitaryQFT.Product.DyadicLift
import UnitaryQFT.Product.Rayleigh
import UnitaryQFT.Product.ChunkWiring
import UnitaryQFT.Product.DyadicSizes

/-! The two local circuits in Appendix G. Neither the recursive
tests nor the circuit on the original pair of registers are assumed.
The support sizes in the two tails are fixed fractions of the array.
The second tail needs extra precision to pay for the first support. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Modular

abbrev Coord (k : ℕ) := Fin ((2*k)^10)
abbrev ArrayGrid (m k a j : ℕ) :=
  Grid (m+1) (Fin (positions (span a j) (Coord k)))
abbrev ArrayWords (p k a j : ℕ) := Words p (span a j) (Coord k)

variable {s k m p q a j z l e b r : ℕ} [NeZero p]

/-- Diagonal amplitudes of the masked array circuit after the
change of modulus. The off-diagonal entries are unrestricted. -/
def Masked (m p k a j e l b : ℕ) [NeZero p] : Prop :=
  let N := bits p a j (Coord k)
  let S := support (m+1) p (threshold k) (span a j) (N / firstLoss k e) (Coord k)
  let T := support (m+1) p (threshold k) (span a j) (N / (2*loss k)) (Coord k)
  ∃ (R : ArrayGrid m k a j → ArrayGrid m k a j → ℂ)
    (U : Sq (ArrayWords p k a j × ArrayWords p k a j)),
    Compiles U b ∧ (∀ x y, ‖R x y‖ ≤ 1) ∧ (∀ x y, ‖R x y - 1‖ ≤ 1/4) ∧
    (∀ y, tail S (fun x => R x y) ≤ 1/(2:ℝ)^(l+3)) ∧
    (∀ x, tail T (R x) ≤ 1/(2:ℝ)^(l+3+N/e)) ∧
    ∀ x y, ‖U (enc p x,enc p y) (enc p x,enc p y) - wave x y * R x y‖ ≤ 1/(2:ℝ)^(l+3)

/-- Only the remainder in the chunk expansion needs a separate circuit. -/
def Correction (s p M q l r : ℕ) : Prop :=
  ∃ Z : Sq (Shift s), Compiles Z r ∧
    ∀ w, ‖Z w w - turn (correction s p M q w)‖ ≤ 1/(2:ℝ)^(l+3)

/-- The coefficient of the arithmetic cost is independent of the width,
the precision and the recursion depth. -/
theorem assemble (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hp : m+1+1 = 2^p) (hq : 0 < q) (hpq : p = 8*q)
    (ha : a = 2^z * (2^k)^2) (hpa : p ≤ 2^(2*a)) (hj : 4*a*p < 2^j)
    (hcol : 4*columns (span a j) (Coord k) ≤ 2^p)
    (hi : 9*((s+q-1)/q) ≤ span a j * Fintype.card (Coord k))
    (he : 0 < e) (hn : 4*e ≤ bits p a j (Coord k))
    (core : Masked m p k a j e l b) (tiny : Correction s p (m+1) q l r) :
    Nonempty (Trial s l (r+(b+multiplier k (Coord k)*bits p a j (Coord k)+14))) := by
  let N := bits p a j (Coord k)
  have hc : Fintype.card (Coord k) = (2*k)^10 := Fintype.card_fin _
  have hk' : 0 < k := by omega
  have ha' : 0 < a := by rw [ha]; positivity
  obtain ⟨G,hm⟩ := FixedLift.dyadic_tests (M := m+1) Base.graph_family.matchings hk hb hc ha hpa
  obtain ⟨ht,hs,hd,hcost⟩ := budgets hk' le_rfl hc hj he hn
    (u := N / firstLoss k e) (v := N / (2*loss k)) le_rfl le_rfl
  obtain ⟨x,y,hx,hy,hxy⟩ := chunk_wiring (I := Fin (span a j) × Coord k) hp hq
    (by omega) hpq.le (s := s) (by rwa [Fintype.card_prod,Fintype.card_fin])
  obtain ⟨R,U,hU,hR,hr,hS,hT,hcore⟩ := core
  obtain ⟨Z,hZ,hcor⟩ := tiny
  refine wired_trial hp hk hb le_rfl hc G ha' hm ht hs hcol (by positivity) hd
    hx hy R hR hr hS (fun x => (hT x).trans ?_) hU hcore hZ (fun w => ?_) ?_
  · exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hcost _))
  · rw [hxy]; exact hcor w
  · have hc' : 0 < 4*Fintype.card (Coord k) := by rw [hc]; positivity
    have hg : span a j*p ≤ bits p a j (Coord k) := by
      rw [bits_eq]; exact Nat.le_mul_of_pos_left _ hc'
    gcongr

end UnitaryQFT.Product.Cyclic.Fixed
