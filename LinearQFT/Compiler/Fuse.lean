import LinearQFT.Compiler.Weighted

/-! Rejoin the two qubits of a used slot with the untouched part of the bank. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

def group (X : Type) {Y Z W : Type} (e : W ≃ Y × Z) :
    X × W ≃ (X × Y) × Z :=
  ((Equiv.refl X).prodCongr e).trans (Equiv.prodAssoc _ _ _).symm

theorem group_wire (X : Type) [Reg X] {Y Z W : Type} [Reg Y] [Reg Z] [Reg W]
    {e : W ≃ Y × Z} (he : Wiring e) : Wiring (group X e) :=
  ((Wiring.refl X).prod he).trans (Wiring.assoc _ _ _).symm

section
variable {X Y Z W : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype Z] [Fintype W]

theorem fuse {M : Sq ((X × Y) × Z)} {N : Sq (X × Y)} {U : Sq X}
    {v w : Ket Z} {y y' : Ket Y} {s s' : Ket W} {c d : ℂ} (e : W ≃ Y × Z)
    (hs : ∀ a, s a = y (e a).1 * v (e a).2) (hs' : ∀ a, s' a = y' (e a).1 * w (e a).2)
    (hm : M * appendKet _ v = c • (appendKet _ w * N))
    (hn : N * appendKet _ y = d • (appendKet _ y' * U)) :
    M.submatrix (group X e) (group X e) * appendKet _ s =
      (d*c) • (appendKet _ s' * U) := by
  ext ⟨x,a⟩ b
  rw [apply_append,Matrix.smul_apply,smul_eq_mul,append_apply,hs']
  let r := (e a).1
  let z := (e a).2
  calc
    _ = ∑ p : Y × Z, M ((x,r),z) ((b,p.1),p.2) * (y p.1 * v p.2) := by
      exact Fintype.sum_equiv e _ _ (fun j => by rw [hs]; rfl)
    _ = ∑ i, c * (w z * N (x,r) (b,i)) * y i := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      rw [← expand_branch hm, sum_mul]
      exact sum_congr rfl (fun j _ => by ring)
    _ = c*w z * (d * (y' r * U x b)) := by
      rw [← expand_branch hn,mul_sum]
      exact sum_congr rfl (fun i _ => by ring)
    _ = _ := by dsimp [r,z]; ring

end

/-- A profile viewed from the active slot. The complementary bank may
change during the recursive call. -/
structure Access (S T : Bank) (Y : Type) [Reg Y] (s : S.Profile) (v w : Ket Y) where
  e : S.W ≃ Y × T.W
  wires : Wiring e
  base : T.Profile
  finish : T.Profile → S.Profile
  before : ∀ a, S.state s a = v (e a).1 * T.state base (e a).2
  after : ∀ x a, S.state (finish x) a = w (e a).1 * T.state x (e a).2
  multiplier : ℝ
  ge : 1 ≤ multiplier
  account : ∀ x t, S.value (finish x) t = multiplier * T.value x t

end LinearQFT.Compiler
