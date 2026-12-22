import UnitaryQFT.Routing.Generate
import UnitaryQFT.Inner.Windows

/-! Compose a fixed number of diagonal circuits on the same registers. Each circuit has its own auxiliary qubits, so the zero blocks multiply and the errors add. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Wide

open BitPlans Inner Calibration
variable {w a h m n i j r k p g C D s t b : ℕ}


variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {f t : A → ℂ} {δ ε : ℝ}

abbrev Net (f : A → ℂ) (δ : ℝ) (g : ℕ) :=
  Drawing.Certified (fun c : Circuit A => Approx c f δ) g

namespace Net

@[inline] def bound (x : Net f δ g) (he : δ ≤ ε) (hg : g ≤ k) : Net f ε k :=
  ⟨x.circuit,x.works.weaken he,x.cost.mono hg⟩

@[inline] def same (x : Net f δ g) (e : ∀ a, f a = t a) : Net t δ g :=
  ⟨x.circuit,(funext e) ▸ x.works,x.cost⟩

@[inline] def pull (x : Net f δ g) (e : Pos A ≃ Fin n) (r : Read B A) {u : B → A}
    (hr : Reads r u) : Net (fun z => f (u z)) δ (g+49*n) :=
  ⟨pullList e r x.circuit,x.works.project e hr,pullList_size x.cost e r⟩

theorem product_ok (e : Pos A ≃ Fin a) {v : Fin m → A → ℂ}
    (hv : ∀ i x, ‖v i x‖ = 1) (c : ∀ i, Net (v i) δ g) :
    Approx (pool g m (fun i => (c i).circuit) (fun i => (c i).cost.space))
      (fun z => ∏ i, v i z) (m*δ) := by
  choose t ht he using fun i => (c i).works
  refine ⟨_,pool_diagonal _ ht,fun x => ?_⟩
  have hn (i : Fin m) : ‖t i x‖ ≤ 1 := by simpa using entry_small (ht i) e x x
  simpa only [card_univ,Fintype.card_fin] using Strips.perturb (fun i => t i x)
    (fun i => v i x) hn (fun i => hv i x) (fun i => he i x) univ

@[inline] def product (e : Pos A ≃ Fin a) {v : Fin m → A → ℂ}
    (hv : ∀ i x, ‖v i x‖ = 1) (c : ∀ i, Net (v i) δ g) :
    Net (fun z => ∏ i, v i z) (m*δ) (m*g) :=
  ⟨pool g m (fun i => (c i).circuit) (fun i => (c i).cost.space), product_ok e hv c,
    pool_size _ (fun i => (c i).cost) le_rfl⟩

end Net

end Wide

end UnitaryQFT.Preprocessing.Wired
