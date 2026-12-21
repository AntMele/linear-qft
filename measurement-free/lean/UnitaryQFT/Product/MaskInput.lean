import UnitaryQFT.Product.MaskStability

/-! The remaining masking estimate is local to the accepted
transcripts of Appendix G.3. We ask for error on one column at a
time. The two correlations and the change of modulus follow in Lean. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open LinearQFT LinearQFT.Circuit Finset Matrix Filter Represent
open scoped Classical

variable {p k a j dx dy u v g : ℕ}
local notation "G" => Double p k a j
local notation "N" => Fixed.bits p a j (Coord k)

def MaskInput (p k a j dx dy u v g : ℕ) : Prop :=
  let n := Fixed.bits p a j (Coord k)
  let t := Transfer.dim (threshold k)
  let W := Double p k a j
  ∃ (J : Type) (_ : Reg J) (_ : Fintype J) (_ : DecidableEq J)
    (f r : W → W → J → W → ℂ) (U : Sq ((W × W × W) × J)),
    width J ≤ g ∧ Compiles U g ∧
    (∀ x y z i, U ((x,y,z),i) ((x,y,z),zeros J) = wave x y * r z y i x) ∧
    (∀ z y x, ∑ i, ‖r z y i x - f z y i x‖^2 ≤ (1/(2:ℝ)^(n/u+2))^2) ∧
    (∀ z y x, ∑ i, ‖f z y i x‖^2 ≤ 1) ∧
    (∀ x y, ‖mixed f x y - 1‖ ≤ 1/16) ∧
    (∀ z y, ∑ i, ∑ l ∈ univ \ Mask.sparse (2*p) _ (t/2) (((n/dx:ℕ):ℝ)/2),
      ‖coeff (f z y i) l‖^2 ≤ 1/(2:ℝ)^(n/u)) ∧
    (∀ x, ∑ l ∈ univ \ Mask.sparse (2*p) _ t ((n/dy:ℕ):ℝ), ‖coeff (mixed f x) l‖^2 ≤
      1/(2:ℝ)^(n/v))

theorem MaskInput.correlate (h : MaskInput p k a j dx dy u v g) (hp : 0 < p) :
    Correlation p k a j dx dy u v (6*g + 2322*N) := by
  obtain ⟨J,c,d,b,f,r,U,hJ,hU,hr,he,hf,hb,hx,hy⟩ := h
  have hn (z y x : G) : ∑ i, ‖r z y i x‖^2 ≤ 1 := by
    simpa only [hr,norm_mul,wave_norm,one_mul] using transcript_norm hU (x,y,z)
  have hc := both_cost r hU hr
  have hg : 4*g + Fintype.card (Fin (positions (span a j) (Coord k))) *
      (1149*(2*p)+24) + 2*width J ≤ 6*g + 2322*N := by
    rw [Fintype.card_fin]
    have hn' := Nat.le_mul_of_pos_left (positions (span a j) (Coord k)) hp
    unfold Fixed.bits
    ring_nf
    linarith
  refine ⟨mixed f,_,hc.mono hg,mixed_bound hf,hb,mixed_mass hf,mixed_tail f _ hx,hy,?_⟩
  intro x y
  rw [diagonal_apply_eq,← mul_sub,norm_mul,wave_norm,one_mul]
  refine (both_stable hn hf (by positivity) he x y).trans ?_
  rw [pow_add]
  norm_num
  ring_nf
  exact le_rfl

def TranscriptMask (k : ℕ) : Prop :=
  ∀ dy : ℕ, 0 < dy → ∃ v : ℕ, 0 < v ∧
    ∀ dx : ℕ, 0 < dx → ∃ u g : ℕ, 0 < u ∧
    ∀ᶠ s : ℕ in atTop, ∀ a j : ℕ,
      let p := 8*paperWidth s
      400*s ≤ bits p a j (Coord k) → bits p a j (Coord k) < 800*s →
      MaskInput p k a j dx dy u v (g*s)

theorem TranscriptMask.dyadic (h : TranscriptMask k) : DyadicMask k := by
  intro dy hy
  obtain ⟨v,hv,hd⟩ := h dy hy
  refine ⟨v,hv,fun dx hx => ?_⟩
  obtain ⟨u,g,hu,hg⟩ := hd dx hx
  refine ⟨u,6*g+2322*800,hu,?_⟩
  filter_upwards [hg] with s h
  intro a j p hl hr
  have hp : 0 < p := by unfold p paperWidth; positivity
  obtain ⟨B,U,hU,hrest⟩ := (h a j hl hr).correlate hp
  exact ⟨B,U,hU.mono (by
    rw [add_mul,mul_assoc,mul_assoc]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2322 hr.le)),hrest⟩

end UnitaryQFT.Product.Cyclic.Fixed
