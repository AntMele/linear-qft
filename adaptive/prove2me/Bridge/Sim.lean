import Bridge.Coordinates
import LinearQFT.Circuit.Program

/-! A simulation may move live registers, but must leave the spectator in place.
The output placement may depend on the classical outcome. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

variable {A B C D : Type} [Reg A] [Reg B] [Reg C] [Reg D]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {g k s t : ℕ} {F : Process A B}

def Sim (F : Process A B) (k s : ℕ) : Prop :=
  ∀ {R : Type} [Reg R] [Fintype R] [DecidableEq R] {w : ℕ},
    s + width R ≤ w → ∀ x : Place w (A × R),
      ∃ y : F.Outcome → Place w (B × R), (∀ i, snd (y i) = snd x) ∧
        Runs (enc x) (fun i => enc (y i) * onLeft (F.K i) R) k

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem Sim.mono (h : Sim F g s) (hg : g ≤ k) (hs : s ≤ t) : Sim F k t := by
  intro R _ _ _ w hw x
  obtain ⟨y,hy,hr⟩ := h (by omega) x
  exact ⟨y,hy,hr.mono hg⟩

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem Sim.rename {G : Process A B} (h : Sim F g s)
    (e : G.Outcome ≃ F.Outcome) (hk : ∀ i, G.K i = F.K (e i)) : Sim G g s := by
  intro R _ _ _ w hw x
  obtain ⟨y,hy,hr⟩ := h hw x
  refine ⟨fun i => y (e i), fun i => hy _, ?_⟩
  simp only [hk]
  exact hr.rename e

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq C] in
theorem Sim.bind {G : F.Outcome → Process B C} (h : Sim F g s)
    (j : ∀ i, Sim (G i) k t) : Sim (F.bind G) (g+k) (max s t) := by
  intro R _ _ _ w hw x
  obtain ⟨y,hy,hr⟩ := h (R := R) (w := w) (by omega) x
  choose z hz ht using fun i => j i (R := R) (w := w) (by omega) (y i)
  refine ⟨fun o => z o.1 o.2, fun o => (hz o.1 o.2).trans (hy _), ?_⟩
  exact hr.bind (J := fun i => (G i).Outcome)
    (U := fun i a => enc (z i a) * onLeft ((G i).K a * F.K i) R) (k := k)
    (fun i => by simpa only [Matrix.mul_assoc,left_mul] using (ht i).mul (onLeft (F.K i) R))

omit [DecidableEq B] in
theorem Sim.left (h : Sim F g s) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Sim (F.withRef C) g (s + width C) := by
  intro R _ _ _ w hw x
  obtain ⟨y,hy,hr⟩ := h (R := C × R) (w := w) (by rw [width_prod]; omega) (nest x)
  refine ⟨fun i => unnest (y i), fun i => ?_, ?_⟩
  · apply Function.Embedding.ext; intro j
    exact congrArg (fun z : Place w (C × R) => z (Sum.inr j)) (hy i)
  · simpa only [nest_in,nest_out] using! hr.mul (pull (Equiv.prodAssoc A C R))

omit [Fintype C] [DecidableEq C] [DecidableEq B] [DecidableEq D] in
theorem Sim.view (h : Sim F g s) {o : D ≃ B} {i : C ≃ A}
    (ho : Wiring o) (hi : Wiring i) : Sim (F.coords o i) g s := by
  intro R _ _ _ w hw x
  obtain ⟨x',hx,hp⟩ := relabel_left hi x
  obtain ⟨y,hy,hr⟩ := h hw x'
  choose z hz he using fun a => relabel_left ho.symm (y a)
  have ho' (a) (d : D) (r : R) : loc (y a) (o d,r) = loc (z a) (d,r) := by
    simpa using (he a (o d) r).symm
  have hh : ∀ p : C × R, loc x' (i p.1,p.2) = loc x p := fun p => hp _ _
  have hout (a : F.Outcome) := view_out (F.K a) i o (ho' a)
  refine ⟨z,fun a => (hz a).trans ((hy a).trans hx),?_⟩
  simpa only [enc_pull hh,hout] using! hr.mul (pull (fun p : C × R => (i p.1,p.2)))

end LinearQFT.Bridge
