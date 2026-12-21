import UnitaryQFT.Product.Changed

/-! The two cyclic checks. We reuse the graph with both orientations,
so the same mixing estimate applies throughout. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Net
open Finset Matrix Shear
open scoped Classical
variable {M p b D R T g t : ℕ} [NeZero p] {I C : Type} [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C] (G : Net p b I C)

def test (M : ℕ) :=
  pair (G.rev.small (M := M)) G.small (G.part 0)

structure Valid (M D R T g t : ℕ) : Prop where
  modulus : M+1 = 2^p
  threshold : 4 ≤ D
  positive : 0 < b
  capacity : 0 < T
  size : 0 < Fintype.card (I × ZMod p)
  sparse : 2*(b^2*((1+4*b*(R+1))*t)) ≤ T*Fintype.card (I × ZMod p)
  rare : 8*(T^2*((1+4*b*(R+1))*t) + 20*g^2*(b^2*((1+4*b*(R+1))*t))) ≤ T^2*Fintype.card (I × ZMod p)
  huge : 12800*(R+1)*g^4 ≤ T^2
  doubling : D ≤ 32*2^R
  margin : 8192*(Fintype.card (Ports b)*Fintype.card C+1) ≤ D
  rotation : b * Fintype.card C + 1 ≤ 2^R
  degree_bound : 16*(R+1)*(640*(R+1)*g^2) ≤ b
  mixing : G.Mix g
  sender : G.Sends M
  receiver : G.Detects M T
  reverse_sender : G.rev.Sends M
  reverse_receiver : G.rev.Detects M T

variable [NeZero M]

theorem reduce (h : G.Valid M D R T g t) (u v)
    (ht : total (weight p D) (four p D) u v ≤ t) (hg : (G.test M).good u v) :
    4*(four p D ((G.test M).U *ᵥ u) + four p D ((G.test M).V *ᵥ v)) ≤
      weight p D (z u) + weight p D (x v) := by
  have hf := G.single h.modulus h.positive h.capacity h.size h.sparse h.rare
    h.huge h.doubling h.margin h.mixing h.sender h.receiver
  have hr := G.rev.single h.modulus h.positive h.capacity h.size h.sparse h.rare
    h.huge h.doubling h.margin (G.rev_mix h.mixing) h.reverse_sender h.reverse_receiver
  rw [rev_part] at hr
  exact retained _ _ (by omega) h.positive h.degree_bound weight_neg hf hr
    (G.rev.changed h.modulus h.threshold h.rotation)
    (G.changed_sub h.modulus h.threshold h.rotation) u v ht hg

theorem on_zero (h : G.Valid M D R T g t) (u v)
    (ht : four p D u + four p D v ≤ t)
    (hg : (G.test M).good (Sum.elim u 0) (Sum.elim v 0)) :
    (G.test M).U *ᵥ Sum.elim u 0 = 0 ∧ (G.test M).V *ᵥ Sum.elim v 0 = 0 :=
  recover _ _ weight_zero (four_faithful h.modulus h.threshold) (G.reduce h) u v ht hg

variable {I' J : Type} [Fintype I'] [DecidableEq I'] (H : Net p b I' C)

/-- Down and up steps of the recursion. The subproblem acts on the
four middle groups, while H recovers the reserved groups. -/
theorem step (h : G.Valid M D R T g t) (k : H.Valid M D R T g t)
    (sub : Check M (Fin 4 × (I × C)) ((I' × C) ⊕ (I' × C)) J)
    (ih : sub.kills (fun u v => four p D u + four p D v) (t/4)) :
    ((G.test M).descend sub (H.test M)).kills
      (fun u v => (four p D (u ∘ Sum.inl) + four p D (v ∘ Sum.inl)) +
        total (weight p D) (four p D) (u ∘ Sum.inr) (v ∘ Sum.inr)) t := by
  refine Check.descend_kills (w := total (weight p D) (four p D))
    (W := fun u v => four p D u + four p D v) (r := fun u v => four p D u + four p D v)
    (G.test M) sub (H.test M) t ?_ ih (H.on_zero k)
  intro u v ht hg
  apply (G.reduce h u v ht hg).trans
  unfold total
  omega

end UnitaryQFT.Product.Cyclic.Net
