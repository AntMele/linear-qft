import UnitaryQFT.Crossing.Normalize
import UnitaryQFT.Retain.Average

/-! A pointwise error bound for diagonal blocks is preserved by classical addressing and by a uniform average over additional registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}

variable [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {f t : A → ℂ} {v : B → ℂ} {y : A → B}

@[inline] def address (x : Wide.Net v δ g) (e : Pos B ≃ Fin b) (c : Code y n) :
    Wide.Net (fun z => v (y z)) δ (9*n+g+b) :=
  ⟨c.plan.use e x.circuit, by
    obtain ⟨_,hv,he⟩ := x.works
    exact ⟨_,c.correct.diag hv e,fun z => he (y z)⟩, Plan.use_size c.cost x.cost e⟩

@[inline] def times (x : Wide.Net f δ g) (z : Wide.Net t ε n) (e : Pos A ≃ Fin a) (hf : ∀ u, ‖f u‖ ≤ 1) :
    Wide.Net (fun u => f u * t u) (δ+ε) (g+n) :=
  ⟨seq x.circuit z.circuit, x.works.mul z.works e hf, x.cost.seq z.cost⟩

@[inline] def attach (x : Block f g) (z : Wide.Net t δ n) (e : Pos A ≃ Fin a) :
    Wide.Net (fun u => f u*t u) δ (g+n) := by
  let c : Wide.Net f 0 g := ⟨x.circuit,⟨_,x.works,by simp⟩,x.cost⟩
  exact Wide.Net.bound (times c z e (fun u => by simpa using entry_small x.works e u u))
    (by simp) le_rfl

@[inline] def star (x : Wide.Net f δ g) :
    Wide.Net (fun z => conj (f z)) δ (7*g) :=
  ⟨adj x.circuit,by
    obtain ⟨u,hu,he⟩ := x.works
    have hh := hu.adj
    rw [diagonal_conjTranspose] at hh
    exact ⟨_,hh,fun z => close_conj (he z)⟩,x.cost.adj⟩

open Sampling

@[inline] def mean {v : A × B → ℂ} (x : Wide.Net v δ g) (e : Pos B ≃ Fin b) :
    Wide.Net (fun u => avg (fun z => v (u,z))) δ (g+9*b) :=
  ⟨Payloads.averageOver e x.circuit,by
    obtain ⟨u,hu,he⟩ := x.works
    have ho := Payloads.over_has hu e
    have hm : Fintype.card B = 2^b := (Fintype.card_congr (word e)).trans (card_word _)
    have hd := (norm_nonneg _).trans (he (zeros (A × B)))
    refine ⟨_,ho,fun z => ?_⟩
    have ht := Crossing.avg_norm (fun y => u (z,y)-v (z,y)) δ hd (fun y => he (z,y))
    rw [Crossing.avg_sub] at ht
    simpa only [avg,hm,Nat.cast_pow,Nat.cast_ofNat] using ht,
    Payloads.over_size x.cost e⟩

end Tiles

end UnitaryQFT.Preprocessing.Wired
