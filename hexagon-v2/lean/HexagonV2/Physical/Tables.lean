import HexagonV2.Physical.Boolean

/-!
# Constant-size gates repeated on independent rows
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

variable {I : Type} [Fintype I] [DecidableEq I]

theorem Local.vector (f : A → Fin n → Bool) : Local f := by
  induction n with
  | zero =>
    have he : f = fun _ => zeros (Fin 0 → Bool) := funext (fun _ => funext (fun i => Fin.elim0 i))
    rw [he]
    exact .constant _ _
  | succ n ih =>
    obtain ⟨g,hg⟩ := (Local.boolean (fun x => f x 0)).pair (ih (fun x i => f x i.succ))
    exact ⟨_,(hg.output (Wiring.cons Bool n).symm).change
      (fun x => (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).apply_symm_apply (f x))⟩

omit [Fintype B] in
theorem Local.of_fun (f : A → B) : Local f := by
  let e := Fintype.equivFin (Pos B)
  have he := (bits_layout B).trans (turn_layout e Bool)
  obtain ⟨n,h⟩ := Local.vector (fun x => turnRows e Bool (Reg.enc (f x)))
  exact ⟨_, (h.output he.symm).change (fun x => (Reg.enc.trans (turnRows e Bool)).symm_apply_apply (f x))⟩

theorem Local.uniform (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
    [DecidableEq B] : ∃ c, ∀ f : A → B, Computes f c c := by
  classical
  choose n hn using fun f : A → B => Local.of_fun f
  refine ⟨univ.sup n,fun f => ?_⟩
  have hh : n f ≤ univ.sup n := Finset.le_sup (f:=n) (mem_univ f)
  exact (hn f).mono hh hh

theorem Computes.array {F : I → A → B} (h : ∀ i, Computes (F i) g d) :
    Computes (fun x : I → A => fun i => F i (x i)) (Fintype.card I*(18*g+width B)) (8*d+9) := by
  have p := (Moves.rows (F:=fun i => toggle (F i)) (fun i => (h i).clean)).view
    (split_layout I A B).symm
  have hc : Fintype.card I*(18*g+width B) = Fintype.card I*(18*g) + Fintype.card I*width B :=
    Nat.mul_add _ _ _
  refine .direct (p.mono (by rw [hc]; omega) le_rfl) (by rw [width_array,hc]; omega) ?_
  intro x
  rw [zeros_array]
  exact Prod.ext rfl (funext fun i => xorSubset_zero _)

theorem table_budget (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
    [DecidableEq B] :
    ∃ c, ∀ (I : Type) [Fintype I] [DecidableEq I] (F : I → A → B),
      Computes (fun x : I → A => fun i => F i (x i)) (Fintype.card I*c) c := by
  obtain ⟨g,hg⟩ := Local.uniform A B
  exact ⟨18*g+width B+9,fun I _ _ F => (Computes.array (F:=F) (fun i => hg (F i))).mono
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (by omega)⟩
end HexagonV2.Physical
