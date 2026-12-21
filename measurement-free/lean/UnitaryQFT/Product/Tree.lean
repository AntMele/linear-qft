import UnitaryQFT.Product.Relabel

/-! The complete binary recursion of Appendix G. Every node has four
times as many input words as retained words. Padding the leaf with zero
rows makes the number of seed words exactly three per retained word. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix
open scoped Classical
variable {M p b D R T g t n m l a : ℕ} [NeZero p] {C : Type} [Fintype C] [DecidableEq C]

abbrev Slice (n : ℕ) (C : Type) := Fin 4 × (Fin n × C)
abbrev Seed (n : ℕ) (C : Type) := Fin 3 × (Fin n × C)
abbrev Node (M n : ℕ) (C : Type) [Fintype C] [DecidableEq C] :=
  Check M (Slice n C) (Fin n × C) (Seed n C)

def firstRow (M n : ℕ) (C : Type) [DecidableEq C] :
    Matrix (Fin n × C) (Slice n C) (ZMod M) :=
  Matrix.of fun u v => if (0,u) = v then 1 else 0

def bottom (M n : ℕ) (C : Type) [Fintype C] [DecidableEq C] : Node M n C where
  U := firstRow M n C
  V := firstRow M n C
  A := 0
  B := 0
  uv := by
    ext i j
    simp [firstRow,Matrix.mul_apply,Matrix.one_apply,eq_comm]
  ab := by simp
  av := by simp
  bu := by simp

theorem bottom_kills [NeZero M] (hp : M+1 = 2^p) (hD : 4 ≤ D) :
    (bottom M n C).kills (fun u v => four p D u + four p D v) 0 := by
  intro u v ht _
  dsimp only at ht
  rw [four_faithful hp hD u (by omega),four_faithful hp hD v (by omega)]
  simp

def side (e : n = 2*m) (C : Type) [Fintype C] :
    ((Fin m × C) ⊕ (Fin m × C)) ≃ (Fin n × C) :=
  Fintype.equivOfCardEq (by simp [e,two_mul,add_mul])

def splitBox (e : n = 2*m) (d : l = 2*n) :
    Fin 4 × Fin l ≃ Boxes (Fin n) (Fin m) :=
  Fintype.equivOfCardEq (by simp [Boxes,e,d]; omega)

abbrev Group (n : ℕ) (C : Type) := (Fin n × C) ⊕ (Fin n × C)

def splitSeed (e : n = 2*m) (d : l = 2*n) (C : Type) [Fintype C] :
    Seed l C ≃ ((Group n C ⊕ Seed n C) ⊕ Group m C) :=
  Fintype.equivOfCardEq (by simp [Group,Seed,e,d]; ring)

def fork (e : n = 2*m) (d : l = 2*n) (G : Net p b (Fin n) C)
    (H : Net p b (Fin m) C) (f : Node M n C) : Node M l C :=
  let sub := f.relabel (Equiv.refl _) (side e C) (Equiv.refl _)
  let r := (G.test M).descend sub (H.test M)
  r.relabel (layout (splitBox e d)) (Fintype.equivOfCardEq (by simp [d,e];ring))
    (splitSeed e d C)

theorem fork_kills [NeZero M] (e : n = 2*m) (d : l = 2*n) (G : Net p b (Fin n) C)
    (H : Net p b (Fin m) C) (f : Node M n C)
    (hg : G.Valid M D R T g t) (hh : H.Valid M D R T g t)
    (ih : f.kills (fun u v => four p D u + four p D v) (t/4)) :
    (fork e d G H f).kills (fun u v => four p D u + four p D v) t := by
  have he := f.relabel_kills (Equiv.refl _) (side e C) (Equiv.refl _)
    (W := fun u v => four p D u + four p D v) ih (by intros; rfl)
  unfold fork
  exact Check.relabel_kills _ _ _ _ (G.step H hg hh _ he) (layout_area _)

def half (a j : ℕ) := 2*a*2^j
def span (a j : ℕ) := 2*half a j

theorem twice (a j : ℕ) : span a (j+1) = 2*span a j := by
  unfold span half
  rw [pow_succ]
  ring

def tree (M a : ℕ) (G : ∀ n : ℕ, Net p b (Fin n) C) :
    (j : ℕ) → Node M (span a j) C
  | 0 => bottom _ _ _
  | j+1 => fork (m := half a j) rfl (twice a j) (G _) (G _) (tree M a G j)

end UnitaryQFT.Product.Cyclic
