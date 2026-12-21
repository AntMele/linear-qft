import UnitaryQFT.Product.FixedLiftCore

/-! Simultaneous mixing for every set of lifted vertices, provided the
unshifted graph exists for both fixed degrees. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.FixedLift
open Base
variable {n p b g L : ℕ} [NeZero p]

theorem graph_exists (hn : 0 < n)
    (hp : p ≤ 2^n) (hb : b ≤ 2^L) (hg : 1224*(L+1) ≤ g)
    (hs : ExistsAt b n) (hd : ExistsAt (b^2) n) (C : Type) :
    ∃ G : Net p b (Fin n) C, G.Mix g := by
  have he (i : Fin 5) : ExistsAt (degree b i) n := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · simpa [degree] using hd
    · simpa [degree] using hs
  unfold ExistsAt at he
  choose σ hσ using he
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨G,hG⟩ := spectral_exists (by simpa using hp : p ≤ 2^(Fintype.card (Fin n)))
    hb hg σ hσ C
  exact ⟨G,G.mix_of_spectral hG⟩

end UnitaryQFT.Product.Cyclic.FixedLift
