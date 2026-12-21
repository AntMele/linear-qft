import UnitaryQFT.Product.RepresentCombined
import UnitaryQFT.Product.TransferMasked

/-! The two correlations and the change of modulus for the masked
layer. The input is the circuit before the first correlation, with its
accepted amplitudes and the two spectral estimates of Appendix G.3. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open LinearQFT LinearQFT.Circuit Finset Matrix Cyclic Cyclic.Fixed
variable {J : Type} [Reg J] [Fintype J] [DecidableEq J]
  {m p k a j e l g rx ry : ℕ} [NeZero p]

local notation "G" => Double p k a j
local notation "N" => Cyclic.Fixed.bits p a j (Coord k)
local notation "D" => Cyclic.threshold k

theorem masked_from_transcripts
    (hp : m+1+1 = 2^p) (hw : 8*D ≤ m+1)
    (hsize : 256 * positions (span a j) (Coord k) ≤ 2^p)
    (hx : rx + 2*((l+4) + Transfer.overhead D*positions (span a j) (Coord k)) ≤
      N/firstLoss k e)
    (hy : ry + 2*((l+4+N/e) + Transfer.overhead D*positions (span a j) (Coord k)) ≤
      N/(2*Fixed.loss k))
    (f : G → G → J → G → ℂ)
    {U : Sq ((G × G × G) × J)} (hu : Compiles U g)
    (he : ∀ x y z i, U ((x,y,z),i) ((x,y,z),zeros J) = wave x y * f z y i x)
    (hb : ∀ x y, ‖mixed f x y - 1‖ ≤ 1/16)
    (hX : ∀ z y, ∑ i, ∑ u ∈ univ \ Mask.sparse (2*p) _ (Transfer.dim D/2) ((rx:ℝ)/2),
      ‖coeff (f z y i) u‖^2 ≤ 1/(2:ℝ)^(l+5))
    (hY : ∀ x, ∑ v ∈ univ \ Mask.sparse (2*p) _ (Transfer.dim D) ry,
      ‖coeff (mixed f x) v‖^2 ≤ 1/(2:ℝ)^(l+4+N/e)) :
    Masked m p k a j e l (4*g + 2*width J + 9322*N + 14) := by
  let G' := 4*g + 2*width J + 2322*N
  have hc := both_cost f hu he
  have hg : 4*g + Fintype.card (Fin (positions (span a j) (Coord k))) *
      (1149*(2*p)+24) + 2*width J ≤ G' := by
    rw [Fintype.card_fin]
    have hn := Nat.le_mul_of_pos_left (positions (span a j) (Coord k)) (NeZero.pos p)
    unfold G' Fixed.bits
    ring_nf
    linarith
  rw [show 4*g + 2*width J + 9322*N + 14 = G' + 7000*N + 14 by unfold G'; ring]
  refine Transfer.masked_second hp hw hsize hx hy (mixed f)
    (mixed_norm f hu he) hb (transcript_mass f hu he)
    (mixed_tail f _ hX) hY (hc.mono hg) ?_
  intro x y
  rw [diagonal_apply_eq]
  change ‖wave x y * both f x y - wave x y * both f x y‖ ≤ _
  rw [sub_self,norm_zero]
  positivity

end UnitaryQFT.Product.Represent
