import UnitaryQFT.Product.Fanout
import UnitaryQFT.Product.Cyclic

/-! Block permutations used between successive cyclic tests. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix
open scoped Classical
variable {M p D t : ℕ} [NeZero p] {I K J C A B E : Type}

namespace Check
variable [Fintype I] [Fintype A] [DecidableEq K] [DecidableEq B]

def relabel (f : Check M I K J) (e : A ≃ I) (o : B ≃ K) (s : E ≃ J) :
    Check M A B E where
  U := f.U.submatrix o e
  V := f.V.submatrix o e
  A := f.A.submatrix s e
  B := f.B.submatrix s e
  uv := by rw [transpose_submatrix,submatrix_mul_equiv,f.uv]; simp
  ab := by rw [transpose_submatrix,submatrix_mul_equiv,f.ab]; rfl
  av := by rw [transpose_submatrix,submatrix_mul_equiv,f.av]; rfl
  bu := by rw [transpose_submatrix,submatrix_mul_equiv,f.bu]; rfl

theorem relabel_kills (f : Check M I K J) (e : A ≃ I) (o : B ≃ K) (s : E ≃ J)
    {w : Grid M I → Grid M I → ℕ} {W : Grid M A → Grid M A → ℕ}
    (h : f.kills w t) (hw : ∀ u v, w (u ∘ e.symm) (v ∘ e.symm) = W u v) :
    (f.relabel e o s).kills W t := by
  intro u v ht hg
  have he : f.good (u ∘ e.symm) (v ∘ e.symm) := by
    simp only [relabel,good,submatrix_mulVec_equiv] at hg
    ext j
    simpa only [Pi.add_apply,Pi.zero_apply,Function.comp_apply,Equiv.apply_symm_apply]
      using congrFun hg (s.symm j)
  obtain ⟨hl,hr⟩ := h _ _ ((hw u v).le.trans ht) he
  simp only [relabel,submatrix_mulVec_equiv,hl,hr]
  exact ⟨rfl,rfl⟩

end Check

namespace Cyclic
open Shear
variable [Fintype I] [Fintype K] [Fintype J]

def cost (p D : ℕ) [NeZero p] (x : C → ZMod M) :=
  (univ.filter fun i : ZMod p => ∃ c, M ≤ D * mag (rot i (x c))).card

theorem weight_cost (x : Grid M (I × C)) :
    weight p D x = ∑ i, cost p D (fun c => x (i,c)) := by
  simp only [weight,active,cost,card_filter,Fintype.sum_prod_type]

theorem four_cost (x : Grid M (Fin 4 × (I × C))) :
    four p D x = ∑ u : Fin 4 × I, cost p D (fun c => x (u.1,u.2,c)) := by
  simp only [four,weight_cost,Fintype.sum_prod_type]

abbrev Boxes (I K : Type) := (Fin 4 × K) ⊕ ((Fin 4 × I) ⊕ (I ⊕ I))
abbrev Area (I K C : Type) := (Fin 4 × (K × C)) ⊕ Triple (Fin 4 × (I × C)) (I × C)

def lay : Boxes I K × C ≃ Area I K C where
  toFun := fun
    | (.inl (a,u),c) => .inl (a,u,c)
    | (.inr (.inl (a,u)),c) => .inr (.inl (a,u,c))
    | (.inr (.inr (.inl u)),c) => .inr (.inr (.inl (u,c)))
    | (.inr (.inr (.inr u)),c) => .inr (.inr (.inr (u,c)))
  invFun := fun
    | .inl (a,u,c) => (.inl (a,u),c)
    | .inr (.inl (a,u,c)) => (.inr (.inl (a,u)),c)
    | .inr (.inr (.inl (u,c))) => (.inr (.inr (.inl u)),c)
    | .inr (.inr (.inr (u,c))) => (.inr (.inr (.inr u)),c)
  left_inv := by
    rintro ⟨u,c⟩
    rcases u with h | h | h | h <;> rfl
  right_inv := by
    rintro (h | h | h | h) <;> rfl

def layout (e : Fin 4 × J ≃ Boxes I K) : Fin 4 × (J × C) ≃ Area I K C :=
  (Equiv.prodAssoc _ _ _).symm.trans ((e.prodCongr (Equiv.refl C)).trans lay)

def areaWeight (p D : ℕ) [NeZero p] (u v : Grid M (Area I K C)) :=
  (four p D (u ∘ Sum.inl) + four p D (v ∘ Sum.inl)) +
    total (weight p D) (four p D) (u ∘ Sum.inr) (v ∘ Sum.inr)

theorem layout_cost (e : Fin 4 × J ≃ Boxes I K) (u : Grid M (Fin 4 × (J × C))) :
    four p D u =
      four p D ((u ∘ (layout e).symm) ∘ Sum.inl) +
      (four p D (q ((u ∘ (layout e).symm) ∘ Sum.inr)) +
        (weight p D (x ((u ∘ (layout e).symm) ∘ Sum.inr)) +
         weight p D (z ((u ∘ (layout e).symm) ∘ Sum.inr)))) := by
  rw [four_cost,← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_sum_type]
  rw [four_cost,four_cost,weight_cost,weight_cost]
  rfl

theorem layout_area (e : Fin 4 × J ≃ Boxes I K) (u v : Grid M (Fin 4 × (J × C))) :
    areaWeight p D (u ∘ (layout e).symm) (v ∘ (layout e).symm) = four p D u + four p D v := by
  rw [layout_cost e u,layout_cost e v]
  unfold areaWeight total
  omega

end Cyclic
end UnitaryQFT.Product
