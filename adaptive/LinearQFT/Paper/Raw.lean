import LinearQFT.Circuit.Round

/-! Lemma IV.2. The physical twirl prepares the ensemble used in the one-bit and independent-copy estimates. -/

noncomputable section
namespace LinearQFT
open Factory Circuit Decoder Resource Matrix

def randomPreparation (p w : ℕ) :=
  Process.prepare (Law.uniform (Pair p)) (randomCopy p w) Unit

theorem imperfect_states {p w : ℕ} (hp : 0 < p) (hw : 0 < w) :
    let F := randomPreparation p w
    F.TP ∧
    Program (max 3 (p+1)) F (103*w*p) (3*p+1) (2*p) ∧
    (∀ Y : Sq Unit, F.act Y = tensor (ensemble (rawLaw p w) labeled) Y) ∧
    (∀ m : ℕ, ensemble (coins p m) (fresh w) = ensemble (batchLaw p w m) productState) ∧
    (∀ (s : Side) (k : Fin p),
      (rawLaw p w).prob (fun a => transition (s.get a) k = true) ≤ alpha w) ∧
    (∀ (m : ℕ) (s : Side) (k : Fin p) (t : ℝ), alpha w < t → t < 1 →
      (batchLaw p w m).prob (fun z =>
        t*m ≤ ((layer (fun i => s.get (z i)) k).card : ℝ)) ≤
        Real.exp (-(m * relEntropy t (alpha w)))) := by
  let P := max 3 (p+1)
  have hc : Program P (randomPreparation p w) (103*w*p) (3*p+1) (2*p) := by
    have hh := Program.coins (I := Pair p) fun z => Program.prepend (A := Unit)
      (random_cost (le_max_left 3 (p+1)) (le_max_right 3 (p+1)) hp w z)
    refine hh.mono ?_ ?_ ?_
    · rw [pair_width]
      nlinarith
    · rw [pair_width,width_unit]
      omega
    · rw [pair_width,add_zero]
  exact ⟨hc.tp,hc,fun Y => by rw [randomPreparation, Process.prepare_act,single_ensemble],
    batch_ensemble p w,single_transition p w,fun m s k _ => transition_tail m s k⟩

end LinearQFT
