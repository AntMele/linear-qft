import UnitaryQFT.Listing.Action

/-! A call on a subset of wires acts as the identity on the remaining
register, even when it is entangled with the input to the call. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {n N : ℕ} {d δ : ℝ}
  {gs ts : List (Gate n)} {x y z : A → State n} {U V : Sq A}

structure Frame (e : Fin n ↪ Fin N) (f : B → State n → State N) : Prop where
  onWires : ∀ b, OnWires e (f b)
  distinct : Function.Injective (Function.uncurry f)

variable {e : Fin n ↪ Fin N} {f : B → State n → State N}

omit [DecidableEq A] [Fintype A] in
theorem Frame.pack (x : A → State n) (f : B → State n → State N) :
    move (Function.uncurry f) * onRight B (move x) =
    move (fun z : B × A => f z.1 (x z.2)) := by
  ext i ⟨b,a⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, onRight_apply, mul_ite,
    mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [move, mul_ite]

theorem Frame.commutes (h : Frame e f) (gs : List (Gate n)) :
    run (gs.map (Gate.relocate e)) * move (Function.uncurry f) =
    move (Function.uncurry f) * onRight B (run gs) := by
  ext i ⟨b,s⟩
  have hh := congrArg (fun M => M i s) ((h.onWires b).list gs)
  dsimp only at hh
  rw [move_col] at hh ⊢
  rw [show Function.uncurry f (b,s) = f b s from rfl,hh]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,onRight_apply,mul_ite,mul_zero,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

omit [DecidableEq A] in
theorem Acts.right (h : Acts gs x y U d) (hd : 0 ≤ d) (hf : Frame e f) :
    Acts (gs.map (Gate.relocate e))
      (fun z : B × A => f z.1 (x z.2)) (fun z => f z.1 (y z.2)) (onRight B U) d := by
  rw [Acts,← Frame.pack,← Frame.pack y,← Matrix.mul_assoc,hf.commutes,Matrix.mul_assoc,
    Matrix.mul_assoc,← onRight_mul,← onRight_mul]
  exact post (iso_of_injective hf.distinct) (Near.onRight h hd B)

omit [DecidableEq A] in
theorem Acts.left (h : Acts gs x y U d) (hd : 0 ≤ d) (hf : Frame e f) :
    Acts (gs.map (Gate.relocate e))
      (fun z : A × B => f z.2 (x z.1)) (fun z => f z.2 (y z.1)) (onLeft U B) d := by
  have he : (onRight B U).submatrix (Equiv.prodComm A B) (Equiv.prodComm A B) =
      onLeft U B := by ext ⟨i,b⟩ ⟨j,c⟩; simp [onRight_apply, onLeft_apply]
  rw [← he]
  exact (h.right hd hf).reindex (Equiv.prodComm A B) (Equiv.prodComm A B)

omit [DecidableEq A] in
theorem Acts.place {f : State n → State N} (h : Acts gs x y U d) (hf : OnWires e f) :
    Acts (gs.map (Gate.relocate e)) (f ∘ x) (f ∘ y) U d := by
  have hi : Function.Injective f := by
    intro x y he
    funext j
    rw [←hf.read x j,←hf.read y j,he]
  have k := post (iso_of_injective hi) h
  rw [←Matrix.mul_assoc,←hf.list,Matrix.mul_assoc,move_mul,←Matrix.mul_assoc (move f),
    move_mul] at k
  exact k

end UnitaryQFT.Preprocessing.Listing
