import LinearQFT.Assembly.Safety

/-! Composition and reindexing retain the exact same physical tape. -/

noncomputable section
namespace LinearQFT.Assembly.Exec
open Circuit Circuit.Program Matrix

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {S T R : Set Wire} {x : Frame A} {y : Frame B} {z : Frame C}
  {F : Process A B} {G : Process B C} {t : F.Outcome → Tape} {u : G.Outcome → Tape}

theorem seq (hf : Exec S T x y F t) (hg : Exec T R y z G u) :
    Exec S R x z (F.seq G) (fun o => t o.1 ++ u o.2) := hf.bind (G := fun _ => G) (fun _ => hg)

theorem pre {U : Op A B} {v : Tape}
    (h : Exec S T x y (Process.single U) (fun _ => v)) (hg : Exec T R y z G u) :
    Exec S R x z (before U G) (fun o => v ++ u o) :=
  (h.seq hg).rename (G := before U G) (((Equiv.uniqueProd G.Outcome Unit).symm).trans
    (Equiv.sigmaEquivProd _ _).symm) (fun _ => rfl)

theorem post (hf : Exec S T x y F t) {V : F.Outcome → Op B C} {v : F.Outcome → Tape}
    (h : ∀ o, Exec T R y z (Process.single (V o)) (fun _ => v o)) :
    Exec S R x z (after F V) (fun o => t o ++ v o) :=
  (hf.bind (G := fun o => Process.single (V o)) (u := fun o _ => v o) h).rename (G := after F V)
    (Equiv.sigmaUnique F.Outcome (fun _ => Unit)).symm (fun _ => rfl)

theorem joint (hf : Exec S T x y F t) (hg : Exec T R y z G u) :
    Exec S R x z (chain F G) (fun o => t o.1 ++ u o.2) :=
  (hf.seq hg).rename (G := chain F G) (Equiv.sigmaEquivProd F.Outcome G.Outcome).symm (fun _ => rfl)

theorem single_mul {U : Op A B} {V : Op B C} {r s : Tape}
    (h : Exec S T x y (Process.single U) (fun _ => r))
    (hv : Exec T R y z (Process.single V) (fun _ => s)) :
    Exec S R x z (Process.single (V * U)) (fun _ => r ++ s) := h.pre hv

theorem layout {e : A ≃ B} (he : View e x y) :
    Exec S S x y (Process.single (perm e)) (fun _ => []) := by
  have hm : (1 : Sq B).submatrix (Equiv.refl B) e = perm e := by
    ext i j; simp [perm, Matrix.one_apply]
  have hc := (coherent (Emit.skip (S := S))).view (View.refl y) he
  rw [← hm]
  exact hc

theorem append {v : Ket B} {l : List (Pos B)} {r : Tape} (hy : Good S y) (hl : Lists l)
    (hv : Prepare S y v r) :
    Exec (S ∪ Set.range y) S x (pair x y) (Process.single (appendKet A v))
      (fun _ => clear y l ++ r) := by
  obtain ⟨U,hu,hx⟩ := hv
  have he : onRight A U * zeroIn A B = appendKet A v := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, zeroIn, append_product, right_product, hx, append_product]
  rw [← he]
  exact (reset hy hl).single_mul (coherent (hu.right x))

theorem prepend {v : Ket B} {l : List (Pos B)} {r : Tape} (hy : Good S y) (hl : Lists l)
    (hv : Prepare S y v r) :
    Exec (S ∪ Set.range y) S x (pair y x) (Process.single (prependKet A v))
      (fun _ => clear y l ++ r) := by
  have he : (appendKet A v).submatrix (Equiv.prodComm _ _) (Equiv.refl A) = prependKet A v := by
    ext ⟨i,j⟩ k; rfl
  rw [← he]
  exact (append hy hl hv).view (View.comm _ _) (View.refl _)

theorem discard {l : List (Pos B)} (hl : Lists l) :
    Exec S (S ∪ Set.range y) (pair x y) x (readRight A B) (observe (A := B) y l) := by
  refine (read (S := S) (x := x) (observe_correct y hl)).rename (G := readRight A B) (Equiv.refl B) ?_
  intro o
  change (readRight A B).K o = (readRight A B).K o * onRight A (1 : Sq B)
  rw [onRight_one, Matrix.mul_one]

theorem discard_left {l : List (Pos A)} (hl : Lists l) :
    Exec S (S ∪ Set.range x) (pair x y) y (readLeft A B) (observe (A := A) x l) := by
  refine ((discard (S := S) (x := y) (y := x) hl).view (View.refl y)
    (View.comm x y)).rename (G := readLeft A B) (Equiv.refl A) ?_
  intro o
  ext i ⟨a,b⟩
  change (readLeft A B).K o i (a,b) = (readRight B A).K o i (b,a)
  simp [readLeft,readRight,and_comm]

end LinearQFT.Assembly.Exec
