import LinearQFT.Expanders.Encoding
import LinearQFT.Decoder.Family

/-! The order in which the graph routine lists the checks is strictly increasing. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

theorem ordered_pair {m n : ℕ} (a b : Fin m) (x y : Fin n) (h : a < b) :
    finProdFinEquiv (a,x) < finProdFinEquiv (b,y) := by
  change x.val + n*a.val < y.val + n*b.val
  have he := Nat.mul_le_mul_left n (show a.val+1 ≤ b.val from h)
  rw [Nat.mul_succ] at he
  omega

theorem monotoneCast {m n h : ℕ} (f : Fin m → Fin n) (hf : StrictMono f)
    (e : h = m) : StrictMono (fun i => f (Fin.cast e i)) := by
  subst h
  exact hf

namespace Seed
variable (K : Seed) {p : ℕ}

def address (z : Column p K.r) (k : Fin 1024) :=
  rightIndex p K.r (K.edge z (portIndex.symm k))

theorem sorted (z : Column p K.r) : StrictMono (K.address z) := by
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := portIndex.surjective i
  obtain ⟨⟨c,d⟩,rfl⟩ := portIndex.surjective j
  intro hij
  change b.val + 32*a.val < d.val + 32*c.val at hij
  simp only [address,Equiv.symm_apply_apply]
  by_cases h : a = c
  · subst c
    have hh := ordered_pair b d (K.table (z.2,b)) (K.table (z.2,d))
      (show b.val < d.val by omega)
    change (finProdFinEquiv (b,K.table (z.2,b))).val +
      (32*bins K.r) * (finProdFinEquiv (a,pointIndex p (endpoint a z))).val <
      (finProdFinEquiv (d,K.table (z.2,d))).val +
      (32*bins K.r) * (finProdFinEquiv (a,pointIndex p (endpoint a z))).val
    exact Nat.add_lt_add_right hh _
  · have hb : b.val < 32 := b.isLt
    have hd : d.val < 32 := d.isLt
    have hn : a.val ≠ c.val := fun H => h (Fin.ext H)
    have hu : a < c := show a.val < c.val by omega
    exact ordered_pair _ _ (finProdFinEquiv (b,K.table (z.2,b)))
      (finProdFinEquiv (d,K.table (z.2,d)))
      (ordered_pair a c (pointIndex p (endpoint a z)) (pointIndex p (endpoint c z)) hu)

def graph (p : ℕ) : Decoder.Graph (count p K.r) (rows p K.r) where
  col x := univ.image (K.address ((leftIndex p K.r).symm x))

theorem col (z : Column p K.r) :
    (K.graph p).col (leftIndex p K.r z) = univ.image (K.address z) := by
  simp only [graph,Equiv.symm_apply_apply]

theorem regular (p : ℕ) : (K.graph p).Regular 1024 := by
  intro x
  obtain ⟨z,rfl⟩ := (leftIndex _ _).surjective x
  rw [K.col,card_image_of_injective _ (K.sorted z).injective,card_univ,Fintype.card_fin]

theorem entry (v : Fin (count p K.r)) (k : Fin ((K.graph p).col v).card) :
    (((K.graph p).col v).orderEmbOfFin rfl k) =
      K.address ((leftIndex p K.r).symm v) (Fin.cast (K.regular p v) k) := by
  let f := K.address ((leftIndex p K.r).symm v)
  have he : (fun i => f (Fin.cast (K.regular p v) i)) =
      ⇑(((K.graph p).col v).orderEmbOfFin rfl) := by
    refine orderEmbOfFin_unique _ (fun i => mem_image.mpr ⟨_,mem_univ _,rfl⟩) ?_
    exact monotoneCast f (K.sorted _) (K.regular p v)
  exact (congrFun he k).symm

end Seed

end LinearQFT.Expanders
