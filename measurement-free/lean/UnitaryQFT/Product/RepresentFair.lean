import UnitaryQFT.Product.Represent

/-! The two shifts use a single fair bit register and one call to the
dyadic array. The diagonal block contains exactly the sum over valid
seeds divided by the number of bit strings. -/
noncomputable section
namespace UnitaryQFT.Product.Represent
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Cyclic.Modular
variable {M p g : ℕ} [NeZero M] {I : Type} [Fintype I] [DecidableEq I]

def fair (p M : ℕ) {I : Type} [Fintype I] [DecidableEq I] [NeZero M]
    (U : Sq (W (2*p) I × W (2*p) I)) (z : W p I × W p I) : ℂ :=
  (∑ w : Grid M (I ⊕ I), U (draw M z w) (draw M z w)) / 2^(p*Fintype.card (I ⊕ I))

private theorem cost (n g : ℕ) (hp : 0 < p) :
    averageCost g (n*(2406*p+402)+(n+n)*(56*p+56)+(51*(2*(2*p)*n)+5))
      (2*(2*p)*n) (p*(n+n)) ≤ g + 7000*p*n + 14 := by
  have hn := Nat.le_mul_of_pos_left n hp
  unfold averageCost
  ring_nf
  omega

theorem fair_cost (hp : M+1 = 2^p) {U : Sq (W (2*p) I × W (2*p) I)}
    (hu : Compiles U g) :
    Compiles (diagonal (fair p M U)) (g + 7000*p*Fintype.card I + 14) := by
  obtain ⟨e,he⟩ := seed_words p (I ⊕ I)
  obtain ⟨w,hw⟩ := bundle_wiring (2*p) I
  have hw' : Projection w := fun i => .inr (hw i)
  have hc := address_cost hp he (fun z t => w (draw M z t)) ((draw_cost hp).map hw')
  have hf := sampler (hu.view hw.symm) (residues_sum e (by omega : M ≤ 2^p)) hc
  simp only [submatrix_apply,Equiv.symm_apply_apply,width_word] at hf
  apply hf.mono
  rw [Fintype.card_sum]
  exact cost _ _ (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hp
    have := NeZero.pos M
    omega)

theorem fair_eq (hp : M+1 = 2^p) (U : Sq (W (2*p) I × W (2*p) I))
    (x y : Grid M I) :
    fair p M U (enc p x,enc p y) =
      (∑ t : Grid M I, ∑ u : Grid M I,
        U (sampleX p t x,sampleY p u y) (sampleX p t x,sampleY p u y)) /
          2^(p*Fintype.card (I ⊕ I)) := by
  rw [fair, ← Fintype.sum_prod_type' (fun t u : Grid M I =>
    U (sampleX p t x,sampleY p u y) (sampleX p t x,sampleY p u y))]
  congr 1
  refine Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow I I (ZMod M)) _ _ ?_
  intro w
  simp only [draw,dec_enc hp]
  rfl

end UnitaryQFT.Product.Represent
