import UnitaryQFT.Amplifier.Reflect

/-! Amplification uses two forward calls and one inverse. The minus sign on the second reflection is observable when the final list is controlled. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open LinearQFT.Blocks
open scoped Matrix.Norms.L2Operator
variable {n w v : ℕ}

def triple (n w : ℕ) (gs : List (Gate (n+w))) :=
  let f := more (w+1) gs
  f ++ reflectList n w false ++ Binary.backwards f ++ reflectList n w true ++ f

theorem triple_size (n w : ℕ) (gs : List (Gate (n+w))) :
    (triple n w gs).length ≤ 9*gs.length + 880*w + 128 := by
  have hh := Binary.backwards_size (more (w+1) gs)
  have he : (more (w+1) gs).length = gs.length := by simp [more]
  simp only [triple,List.length_append]
  have := reflect_size n w true
  have := reflect_size n w false
  omega

theorem triple_spec (n w : ℕ) (gs : List (Gate (n+w))) :
    let f := pad (w+1) ∘ both n w
    Acts (triple n w gs) f f (amplify (init (Word n) 0) (unit n w gs)) 0 := by
  let f := pad (w+1) ∘ both n w
  have h : Acts (more (w+1) gs) f f (unit n w gs) 0 := add_space _ gs _
  have h₁ := h.applyExact (exact_iff.mp (reflect_spec n w false))
  have h₂ := h₁.applyExact (exact_iff.mp (h.inverse (unit_iso gs)))
  have h₃ := h₂.applyExact (exact_iff.mp (reflect_spec n w true))
  have h₄ := h₃.applyExact (exact_iff.mp h)
  simpa only [amplify,reflectUnit,if_true,Bool.false_eq_true,if_false,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc] using h₄

def regroup (n w v : ℕ) (gs : List (Gate (n+w+v))) : List (Gate (n+(w+v))) :=
  gs.map (Gate.relocate (finCongr (Nat.add_assoc n w v)).toEmbedding)

theorem clean (x : Word n) (w v : ℕ) (i : Fin (n+w+v)) :
    pad v (both n w (x,0)) i = line (w+v) x (Fin.cast (Nat.add_assoc n w v) i) := by
  rw [both_zero]
  unfold pad line
  simp only [Fin.coe_cast]
  split_ifs <;> first | rfl | omega

set_option maxHeartbeats 600000 in
theorem regroup_spec {gs : List (Gate (n+w+v))} {V : Sq (Word n)} {d : ℝ}
    (h : let f := fun x : Word n => pad v (both n w (x,0))
         Acts gs f f V d) :
    Acts (regroup n w v gs) (line (w+v)) (line (w+v)) V d := by
  let e := finCongr (Nat.add_assoc n w v)
  have hf : OnWires e.toEmbedding (fun x => x ∘ e.symm) := by
    constructor
    · intro x i
      simp
    · intro x y i hi
      exact False.elim (hi (e.symm i) (e.apply_symm_apply _))
  have he : (fun x : State (n+w+v) => x ∘ e.symm) ∘
      (fun x : Word n => pad v (both n w (x,0))) = line (w+v) := by
    funext x j
    exact clean x _ _ (e.symm j)
  rw [←he,regroup]
  exact Acts.place h hf

theorem triple_error {V : Sq (Word n)} {δ : ℝ}
    (gs : List (Gate (n+w))) (hv : IsIso V) (hd : 0 ≤ δ)
    (hu : 20 * ‖zeroBlock (init (Word n) 0) (unit n w gs) - (2:ℂ)⁻¹ • V‖ ≤ δ^2) :
    Acts (regroup n w (w+1) (triple n w gs)) (line (space w)) (line (space w)) V δ := by
  let f := pad (w+1) ∘ both n w
  let J := init (Word n) (0 : Word w)
  let U := unit n w gs
  have hJ : IsIso J := init_iso _
  have h₀ : Near (amplify J U * J) (J * V) δ := by
    rw [operator_error_iff _ _ hd]
    exact (sq_le_sq₀ (norm_nonneg _) hd).mp ((amplify_bound hJ (unit_iso gs) hv).trans hu)
  have hi : Function.Injective f := by
    intro x y h
    apply (both n w).injective
    funext i
    exact ((pad_on _ _).read _ i).symm.trans
      ((congrFun h _).trans ((pad_on _ _).read _ i))
  have hh := post (iso_of_injective hi) h₀
  apply regroup_spec
  change Acts _ (fun x => f (x,0)) (fun x => f (x,0)) V δ
  have hj : move f * J = move (fun x => f (x,0)) := move_init _ _
  have hx : run (triple n w gs) * move f = move f * amplify J U :=
    exact_iff.mp (triple_spec _ _ gs)
  rw [Acts,←hj,←Matrix.mul_assoc,hx,Matrix.mul_assoc,Matrix.mul_assoc]
  exact hh

end UnitaryQFT.Preprocessing.Amplifier
