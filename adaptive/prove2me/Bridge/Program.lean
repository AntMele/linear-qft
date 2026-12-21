import Bridge.Coherent
import Bridge.Sim
import Bridge.ScanUse

/-!
Translate the gate and space certificate of a QFT process into an adaptive
circuit tree. We reserve one extra wire per random bit. Measurements are
followed by a conditional reset so that later operations can reuse the wire.
-/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

variable {A B I : Type} [Reg A] [Reg B] [Reg I]
  [Fintype A] [Fintype B] [Fintype I] [DecidableEq A] [DecidableEq B]
  {P g s r : ℕ} {F : Process A B}

private theorem input_le (h : Program P F g s r) : width A ≤ s := by
  induction h with
  | coherent _ | reset => omega
  | read => rw [width_prod]
  | bind _ _ ih _ => exact ih.trans (le_max_left _ _)
  | @coins A B I _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih (Classical.arbitrary I)
  | left _ _ ih => rw [width_prod]; omega
  | @view A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i _ _ ih =>
    rw [eq_width i]
    exact ih
  | rename _ _ _ ih => exact ih
  | mono _ _ hs _ ih => exact ih.trans hs

omit [Reg A] [Reg B] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
private theorem scale_left {R : Type} [DecidableEq R] (U : Op A B) (c : ℂ) :
    onLeft (c • U) R = c • onLeft U R := by
  ext ⟨i,j⟩ ⟨k,l⟩
  by_cases hj : j = l <;> simp [onLeft_apply,hj]

omit [DecidableEq B] in
private theorem random [Nonempty I] {G : I → Process A B} (hw : width A ≤ s)
    (h : ∀ i, Sim (G i) g s) :
    Sim (Process.mix (Law.uniform I) G) (2 * width I + g) (width I + s) := by
  intro R _ _ _ w hw' x
  have hr := coins (I := I) x (by rw [width_prod]; omega)
  choose y hy ht using fun i => h i (w := w) (R := R) (by omega) x
  let c (i : I) := (Real.sqrt ((Law.uniform I).mass i) : ℂ)
  refine ⟨fun o => y o.1 o.2, fun o => hy o.1 o.2, ?_⟩
  refine hr.bind (J := fun i => (G i).Outcome)
    (U := fun i a => enc (y i a) * onLeft (c i • (G i).K a) R) (k := g) ?_
  intro i
  simpa only [scale_left, Matrix.mul_smul, Matrix.mul_one] using!
    (ht i).mul (c i • (1 : Sq (A × R)))

/-- Every outcome is simulated with a uniform worst-case gate budget. -/
theorem translate (h : Program P F g s r) : Sim F (2*(g+r)) (s+r) := by
  induction h with
  | coherent h =>
    intro R _ _ _ w hw x
    exact ⟨fun _ => x, fun _ => rfl, ((coherent h (by omega) x).runs).mono (by omega)⟩
  | reset A B =>
    intro R _ _ _ w hw x
    obtain ⟨y,hy,hz⟩ := fresh x B (by omega)
    refine ⟨fun _ => y, fun _ => hy, ?_⟩
    change Runs (enc x) (fun _ : Unit => enc y * onLeft (zeroIn A B) R) _
    rw [init_eq x y hz]
    exact (Step.refl _).runs.mono (Nat.zero_le _)
  | @read A B _ _ _ _ _ _ V g h =>
    intro R _ _ _ w hw x
    obtain ⟨y,hy,hr⟩ := read h x
    exact ⟨fun _ => y, fun _ => hy, hr.mono (by rw [Nat.add_mul,one_mul]; omega)⟩
  | bind _ _ ih j => exact Sim.mono (ih.bind j) (by omega) (by omega)
  | @coins A B I _ _ _ _ _ _ _ _ _ F g s r hf ih =>
    have hw := input_le (hf (Classical.arbitrary I))
    have h₁ : Sim (Process.mix (Law.uniform I) F) (2 * width I + 2 * (g + r)) (width I + (s + r)) :=
      random (G := F) (s := s + r) (g := 2 * (g+r)) (by omega) ih
    rw [show 2 * (g + (width I + r)) = 2 * width I + 2 * (g + r) by omega,
      show s + (width I + r) = width I + (s + r) by omega]
    assumption
  | left _ C ih => exact Sim.mono (ih.left C) le_rfl (by omega)
  | view _ ho hi ih => exact ih.view ho hi
  | rename _ e hk ih => exact ih.rename e hk
  | mono _ hg hs hr ih => exact ih.mono (by omega) (by omega)

end LinearQFT.Bridge
