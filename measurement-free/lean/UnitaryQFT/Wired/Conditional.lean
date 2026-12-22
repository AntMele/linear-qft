import UnitaryQFT.Wired.Cubic

/-! Control the full circuit, including its workspace. On flag zero the zero block is the identity even when the controlled block is a strict contraction. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Listing.Control
variable {A : Type} [Reg A] {n a g : ℕ} {c : Circuit A} {U : Sq A}

def flagOrder (e : Pos A ≃ Fin n) : Pos (Bool × A) ≃ Fin (1+n) :=
  (Equiv.sumCongr finOneEquiv.symm e).trans finSumFinEquiv

def conditional (e : Pos A ≃ Fin n) (c : Circuit A) : Circuit (Bool × A) :=
  literal (flagOrder e) (withControl (n:=n) (w:=c.aux) (Wired.compile c e))

theorem Size.conditional (h : Size c g) (e : Pos A ≃ Fin n) :
    Size (Wired.conditional e c) (76*g+1) := by
  apply (literal_size _ _).mono
  have hh := (Control.size (front n c.aux) (Wired.compile c e)).trans
    (Nat.mul_le_mul_left 75 (h.compile e))
  have := h.space
  unfold withControl
  omega

theorem flag_config (e : Pos A ≃ Fin n) (a : ℕ) (b : Bool) (x : A) :
    config (flagOrder e) (a+1) (b,x) = attach n a b (config e a x) := by
  rw [encode e]
  have hh := congrFun (attach_config n a) (b,word e x)
  dsimp only at hh
  rw [hh]
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inr i => simp [config]
  | inl i =>
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl i => simp [config,flagOrder,controlledWires]; rfl
    | inr i => simp [config,flagOrder,controlledWires]; exact (word_read e x i).symm

theorem attach_inj (n a : ℕ) : Function.Injective (Function.uncurry (attach n a)) := by
  rintro ⟨b,x⟩ ⟨d,y⟩ he
  change attach n a b x = attach n a d y at he
  have hh := front_uses n a
  have hv := congrFun he (front n a).flag
  rw [hh.flag,hh.flag] at hv
  subst d
  refine Prod.ext rfl (funext fun k => ?_)
  exact ((hh.data b).read _ k).symm.trans
    ((congrFun he _).trans ((hh.data b).read _ k))

theorem Has.conditional [DecidableEq A] (h : Has c U) (e : Pos A ≃ Fin n) :
    Has (Wired.conditional e c) (ctrl U) := by
  let l := Wired.compile c e
  have ht := literal_has (flagOrder e) (withControl (n:=n) (w:=c.aux) l)
  have he : Acts (withControl (n:=n) (w:=c.aux) l)
      (Function.uncurry (attach n c.aux)) (Function.uncurry (attach n c.aux)) (ctrl (run l)) 0 :=
    Amplifier.exact_iff.mpr (compiled _ (front_uses n c.aux) l)
  refine Eq.mp (congrArg (Has (Wired.conditional e c)) ?_) ht
  ext ⟨b,i⟩ ⟨d,j⟩
  rw [submatrix_apply,flag_config,flag_config]
  have hx := exact_entry he (attach_inj _ _) (b,config e c.aux i) (d,config e c.aux j)
  dsimp only [Function.uncurry] at hx
  rw [hx,ctrl,ctrl,branches_apply,branches_apply]
  have hu : run l (config e c.aux i) (config e c.aux j) = U i j :=
    h.entry _ _ (initial_holds e _) _ _
  cases b <;> simp [hu,Matrix.one_apply,(initial_holds e c.aux).injective.eq_iff]

end UnitaryQFT.Preprocessing.Wired
