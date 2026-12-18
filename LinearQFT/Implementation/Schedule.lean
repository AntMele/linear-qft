import LinearQFT.Implementation.Slots

/-!
The consumer list for Lemma III.1. The input coordinates are kept fixed
throughout. Only the final operation permutes the output qubits.
-/

noncomputable section
namespace LinearQFT.Blocks.Layout
open Resource Inject Matrix Slot

variable {b n L : ℕ}

def schedule : {n L : ℕ} → Layout b n L → List (Slot (2*b) (Word n))
  | a, _, .last .. => [blockSlot a (2*b)]
  | _, _, .more (q := q) _ s =>
    ((blockSlot b (2*b)).left (Word q) :: adjacentSlot b q ::
      (schedule s).map (Slot.right (Word b))).map (Slot.coords (joinEquiv b q).symm)

def routing : {n L : ℕ} → Layout b n L → (Word n ≃ Word n)
  | _, _, .last .. => Equiv.refl _
  | _, _, .more (q := q) _ s =>
    (joinEquiv b q).symm.trans ((Equiv.prodCongr (Equiv.refl _) (routing s)).trans (packOut b q))

def unrouted (s : Layout b n L) := s.approx.submatrix s.routing id

theorem schedule_length (s : Layout b n L) : s.schedule.length = copies L := by
  induction s with
  | last => rfl
  | more _ t ih =>
    have := t.dimensions.1
    simp only [schedule, List.length_map, List.length_cons, ih, copies]
    omega

theorem unrouted_step {q : ℕ} (hb : 0 < b) (t : Layout b q L) :
    (more hb t).unrouted =
      (splitOp (qft b) (retained b) t.unrouted).submatrix (joinEquiv b q).symm
        (joinEquiv b q).symm := by
  ext i l
  obtain ⟨⟨j,k⟩,rfl⟩ := (joinEquiv b q).surjective i
  obtain ⟨⟨u,y⟩,rfl⟩ := (joinEquiv b q).surjective l
  have he : (more hb t).routing (joinEquiv b q (j,k)) = packOut b q (j,t.routing k) := by
    simp only [routing, Equiv.trans_apply, Equiv.symm_apply_apply]
    rfl
  rw [unrouted, submatrix_apply, he, id_eq, approx, step_apply, submatrix_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, splitOp_apply]
  rfl

theorem schedule_spec (s : Layout b n L) : Implements s.schedule s.unrouted := by
  induction s with
  | @last a hp ha =>
    have he : (last (b := b) (a := a) hp ha).unrouted = qft a := rfl
    rw [schedule, he, ← Matrix.one_mul (qft a)]
    exact .cons (blockSlot_exact (by omega)) .nil
  | @more q L hb t ih =>
    rw [schedule, unrouted_step, splitOp, ← Matrix.mul_assoc]
    apply Implements.coords
    exact .cons (by rw [supplied_left]; exact (blockSlot_exact (by omega)).withRef _)
      (.cons (adjacentSlot_exact _ _) (ih.right _))

theorem route_result (s : Layout b n L) : perm s.routing * s.unrouted = s.approx := by
  ext i j
  rw [perm_mul, unrouted, submatrix_apply, Equiv.apply_symm_apply, id_eq]

def finish (s : Layout b n L) (F : Process (Word n) (Word n)) : Process (Word n) (Word n) :=
  F.seq (Process.single (perm s.routing))

theorem finish_tp (s : Layout b n L) {F : Process (Word n) (Word n)} (hf : F.TP) :
    (s.finish F).TP := hf.seq (Process.TP.single (perm_iso _))

theorem finish_exact (s : Layout b n L) :
    (s.finish (ideal s.schedule)).Exact s.approx := by
  rw [← s.route_result]
  exact s.schedule_spec.exact.seq (Process.Exact.single _)

theorem finish_error (s : Layout b n L) {F : Process (Word n) (Word n)} {d δ : ℝ}
    (hf : F.TP) (he : F.DiamondLE (ideal s.schedule) d) (hu : Near s.approx (qft n) δ)
    (hδ : 0 ≤ δ) : (s.finish F).DiamondLE (fourierChannel n) (d + 2 * δ) := by
  have H := he.seq (Process.DiamondLE.refl (Process.single (perm s.routing))) hf
    (Process.TP.single (perm_iso _))
  have J := (H.triangle s.finish_exact.diamond).triangle
    (Process.DiamondLE.unitaries s.iso (qft_iso _) hu hδ)
  simpa only [add_zero] using J

end LinearQFT.Blocks.Layout
