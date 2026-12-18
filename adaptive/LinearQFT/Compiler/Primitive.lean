import LinearQFT.Compiler.Bind

/-! Renaming outcomes and lifting exact physical instructions. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

section
variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype Z] [DecidableEq Z]

omit [Fintype Y] [DecidableEq Y] [DecidableEq Z] in
theorem apply_append (M : Op (X × Z) Y) (v : Ket Z) (y : Y) (x : X) :
    (M * appendKet X v) y x = ∑ z, M y (x,z) * v z := by
  simp [Matrix.mul_apply,appendKet,Fintype.sum_prod_type]

omit [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z] in
theorem append_apply (M : Op X Y) (v : Ket Z) (y : Y) (z : Z) (x : X) :
    (appendKet Y v * M) (y,z) x = v z * M y x := by
  simp [Matrix.mul_apply,appendKet]

theorem through (M : Op X Y) (v : Ket Z) :
    onLeft M Z * appendKet X v = appendKet Y v * M := by
  ext ⟨y,z⟩ x
  rw [apply_append,append_apply]
  simp [onLeft_apply,mul_comm]

end

namespace Sim

theorem rename {H : Process A B} (h : Sim S F g r) (e : H.Outcome ≃ F.Outcome)
    (hk : ∀ i, H.K i = F.K (e i)) : Sim S H g r := by
  intro s t
  obtain ⟨a,ha⟩ := h s t
  let b : Refinement S H :=
    { J := fun i => a.J (e i)
      op := fun i => a.op (e i)
      coeff := fun i => a.coeff (e i)
      next := fun i => a.next (e i)
      left := fun i => a.left (e i) }
  refine ⟨b,ha.physical.rename (G := b.process) (Equiv.sigmaCongrLeft (β := a.J) e)
    (fun _ => rfl), fun i => ha.budget (e i), ?_, fun i => ha.moment (e i)⟩
  intro i j hj
  rw [hk]
  exact ha.exact _ _ hj

theorem pre {U : Op A B} (h : Sim S (Process.single U) g r) (hg : Sim S G k m) :
    Sim S (Program.before U G) (g+k) (r+m) :=
  (h.seq hg).rename (((Equiv.uniqueProd G.Outcome Unit).symm).trans
    (Equiv.sigmaEquivProd _ _).symm) (fun _ => rfl)

theorem post (hf : Sim S F g r) {V : F.Outcome → Op B C}
    (h : ∀ i, Sim S (Process.single (V i)) k m) :
    Sim S (Program.after F V) (g+k) (r+m) :=
  (hf.bind (G := fun i => Process.single (V i)) h).rename
    (Equiv.sigmaUnique F.Outcome (fun _ => Unit)).symm (fun _ => rfl)

theorem single_mul {U : Op A B} {V : Op B C} (h : Sim S (Process.single U) g r)
    (hv : Sim S (Process.single V) k m) :
    Sim S (Process.single (V * U)) (g+k) (r+m) := h.pre hv

theorem fixed (h : Runtime F (fun _ => g)) : Sim S F g 0 := by
  intro s t
  let a : Refinement S F :=
    { J := fun _ => Unit
      op := fun i _ => onLeft (F.K i) S.W
      coeff := fun _ _ => 1
      next := fun _ _ => s
      left := fun _ _ => t }
  refine ⟨a,?_,fun _ _ => le_rfl,?_,?_⟩
  · exact ((h.left S.W).rename (G := a.process)
      (Equiv.sigmaUnique F.Outcome (fun _ => Unit)) (fun _ => rfl)).mono
      (fun _ => Nat.le_add_right _ _)
  · intro i j _
    simp only [a,through,one_smul]
  · intro i
    unfold Refinement.mass Refinement.value
    simp only [a,norm_one,one_pow,pow_zero,one_mul]
    exact Moment.one _

theorem mix {I : Type} [Reg I] [Fintype I] [Nonempty I] {H : I → Process A B}
    (h : ∀ i, Sim S (H i) g r) :
    Sim S (Process.mix (Law.uniform I) H) (3*width I+g) r := by
  have hh := (fixed (S := S) (Runtime.sample A I)).bind (C := B) (k := g) (m := r)
    (G := fun i : (draw A I).Outcome => H i) (fun i => h i)
  rw [zero_add] at hh
  refine hh.rename (Equiv.refl _) ?_
  rintro ⟨i,j⟩
  simp [Process.mix,Process.bind,draw,Matrix.mul_smul]

end Sim

end LinearQFT.Compiler
