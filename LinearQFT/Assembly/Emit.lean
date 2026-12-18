import LinearQFT.Assembly.Space

/-!
Meaning of a coherent instruction tape. The physical locations are part
of every rule. A clean register is reset in a specified order and returned
to zero. The scratch set S excludes the live input positions. The language
has no gate for an arbitrary matrix, basis change or unitary permutation.
-/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Matrix

def Lists {I : Type} [Fintype I] (l : List I) := l.Nodup ∧ ∀ i, i ∈ l

def clear {I : Type} (y : I → Wire) (l : List I) : Tape := l.map fun i => .reset (y i)

theorem Lists.length {I : Type} [Fintype I] {l : List I} (h : Lists l) :
    l.length = Fintype.card I := by
  classical
  have he : l.toFinset = Finset.univ := by ext i; simp [h.2]
  rw [← List.toFinset_card_of_nodup h.1,he,Finset.card_univ]

theorem Lists.fin (n : ℕ) : Lists (List.finRange n) :=
  ⟨List.nodup_finRange n,List.mem_finRange⟩

theorem Lists.singleton : Lists [()] := ⟨by simp,by simp⟩

inductive Emit : {A : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    Set Wire → Frame A → Sq A → Tape → Prop
  | skip {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S} {x : Frame A} :
      Emit S x (1 : Sq A) []
  | H {S i} : Emit S (one i) hadamard [.H i]
  | X {S i} : Emit S (one i) (perm flipBit) [.X i]
  | phase {p : ℕ} {S i} (z : Word p) : Emit S (one i) (rotation z) [turn i z]
  | cnot {S i j} : Emit S (pair (one i) (one j)) (perm cx) [.cx i j]
  | seq {A : Type} [Reg A] [Fintype A] [DecidableEq A] {S} {x : Frame A} {U V : Sq A} {t u}
      (h : Emit S x U t) (k : Emit S x V u) : Emit S x (V * U) (t ++ u)
  | left {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {U : Sq A} {t} (h : Emit S x U t) (y : Frame B) :
      Emit S (pair x y) (onLeft U B) t
  | view {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {U : Sq A} {t} (h : Emit S x U t) {e : B ≃ A} {y : Frame B}
      (he : View e y x) : Emit S y (U.submatrix e e) t
  | clean {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {S} {x : Frame A} {y : Frame B} {U : Sq A} {V : Sq (A × B)} {t} {l : List (Pos B)}
      (hy : Owned S y) (hl : Lists l) (h : Emit (S \ Set.range y) (pair x y) V t)
      (restored : V * zeroIn A B = zeroIn A B * U) :
      Emit S x U (clear y l ++ t)

namespace Emit
variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
    {S T : Set Wire} {x : Frame A} {U V : Sq A} {t u : Tape}

theorem right (h : Emit S x U t) (y : Frame B) : Emit S (pair y x) (onRight B U) t :=
  (h.left y).view (View.comm y x)

theorem change (h : Emit S x U t) (he : U = V) : Emit S x V t := he ▸ h

theorem tape (h : Emit S x U t) (he : t = u) : Emit S x U u := he ▸ h

theorem enlarge (h : Emit S x U t) (he : S ⊆ T) : Emit T x U t := by
  induction h generalizing T with
  | skip => exact .skip
  | H => exact .H
  | X => exact .X
  | phase z => exact .phase _
  | cnot => exact .cnot
  | seq _ _ h k => exact (h he).seq (k he)
  | left _ y h => exact (h he).left y
  | view _ hv h => exact (h he).view hv
  | clean hy hl _ hr h =>
    exact .clean (hy.enlarge he) hl (h (Set.diff_subset_diff_left he)) hr

theorem iso (h : Emit S x U t) : IsIso U := by
  induction h with
  | skip => exact iso_one
  | H => exact hadamard_iso
  | X => exact perm_iso _
  | phase => exact diagonal_iso (fun i => by cases i <;> simp)
  | cnot => exact perm_iso _
  | seq _ _ h k => exact k.mul h
  | left _ _ h => exact h.onLeft _
  | view _ _ h => exact h.coords _ _
  | clean _ _ _ hr h => exact restored_iso h hr

theorem fits (h : Emit S x U t) (hx : Good S x) : Fits (Set.range x ∪ S) t := by
  letI : Nonempty (Pos Bool) := ⟨()⟩
  induction h with
  | skip => simp [Fits]
  | H | X => simp [Fits,Pulse.fits,Set.mem_range]
  | phase z => simp [Fits,turn,Pulse.fits,Set.mem_range,ZMod.val_lt]
  | cnot =>
    have hn := hx.separate () ()
    simp only [one_at] at hn
    simp [Fits,Pulse.fits,pair_range,Set.mem_range,hn]
  | seq _ _ h k => exact (fits_append ..).mpr ⟨h hx,k hx⟩
  | left _ _ h =>
    rw [pair_range]
    exact (h hx.left).mono (by intro i hi; simp only [Set.mem_union] at *; tauto)
  | view _ hv h =>
    rw [hv.same]
    exact h (hx.view hv)
  | clean hy _ _ _ h =>
    rw [fits_append]
    constructor
    · intro g hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact Or.inr (hy.mem i)
    · apply (h (hx.reserve hy)).mono
      rw [pair_range]
      rintro w ((hi|hj)|hs)
      · exact .inl hi
      · exact .inr (hy.2 hj)
      · exact .inr hs.1

theorem adjoint (h : Emit S x U t) (ht : UnitaryTape t) : Emit S x Uᴴ (undo t) := by
  induction h with
  | skip => rw [conjTranspose_one]; exact .skip
  | H => rw [adjoint_hadamard]; exact .H
  | X => rw [adjoint_perm]; exact .X
  | phase z => rw [adjoint_rotation]; simp only [undo_cons, turn_back,undo_nil]; exact .phase _
  | cnot => rw [adjoint_perm]; exact .cnot
  | seq _ _ h k =>
    rw [unitary_append] at ht
    rw [conjTranspose_mul,undo_append]
    exact (k ht.2).seq (h ht.1)
  | left _ y h => rw [adjoint_left]; exact (h ht).left y
  | view _ hv h => exact (h ht).view hv
  | clean hy hl hv hr h =>
    rw [unitary_append] at ht
    have hz : ∀ l : Tape, UnitaryTape l → (∀ g ∈ l, g.direct = false) → l = [] := by
      rintro (_|⟨g,l⟩) hu hr'
      · rfl
      · have := hu g (by simp)
        simp [hr' g (by simp)] at this
    have he := hz _ ht.1 (by
      intro g hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      rfl)
    exact (Emit.clean hy hl (h ht.2) (restored_adjoint hv.iso hr)).tape (by simp [he])

end Emit
end LinearQFT.Assembly
