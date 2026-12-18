import LinearQFT.Factory.Correction

/-!
Lemma IV.4. The estimates are computed from the measurement record alone.
The same correction rule is applied on every branch, even on failure.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Decoder.Graph Matrix Finset

variable {p h : ℕ}

def estimate (C : Code h) (o : Checks p h) : Batch p (4*h) :=
  fun i => (C.dec (recorded o.1) i, C.dec (-recorded o.2) i)

def correcting (C : Code h) (p : ℕ) : Process (Input p (4*h) h) (Wires p (4*h)) :=
  ⟨Checks p h, fun o => repair (estimate C o) * (twoReads C.graph p).K o⟩

theorem correcting_tp (C : Code h) (p : ℕ) : (correcting C p).TP := by
  intro x
  have he (e : Batch p (4*h)) (y : Ket (Wires p (4*h))) :
      len (repair e *ᵥ y) = len y := repair_iso e y
  simp only [correcting, ← mulVec_mulVec, he]
  exact twoReads_tp C.graph p x

def correctable (C : Code h) (x : Batch p (4*h)) : Prop :=
  ∀ s : Side, ∀ k : Fin p, ((layer (fun i => s.get (x i)) k).card : ℝ) ≤ C.τ * (4*h : ℕ)

theorem good_correctable (C : Code h) (x : Batch p (4*h))
    (hx : good (C.τ/2) x) : correctable C x := by
  intro s k
  exact (hx s k).le.trans (mul_le_mul_of_nonneg_right (half_le_self C.tau_pos.le)
    (by positivity))

theorem estimate_eq (C : Code h) (x : Batch p (4*h)) (o : Checks p h)
    (hx : correctable C x) (ho : coefTwo C.graph x o ≠ 0) : estimate C o = x := by
  obtain ⟨hu,hv⟩ := twoReads_record C.graph x o ho
  have he : C.dec (C.graph.sums (us x)) = us x := C.recover (hx .u)
  have hf : C.dec (C.graph.sums (vs x)) = vs x := C.recover (hx .v)
  funext i
  rw [estimate, hu, hv, he, hf]
  rfl

theorem ideal_branch (C : Code h) (x : Batch p (4*h)) (o : Checks p h)
    (hx : correctable C x) :
    (correcting C p).K o *ᵥ ready x h = coefTwo C.graph x o • clean p (4*h) := by
  change (repair (estimate C o) * (twoReads C.graph p).K o) *ᵥ ready x h = _
  rw [← mulVec_mulVec, twoReads_clean, mulVec_smul]
  by_cases ho : coefTwo C.graph x o = 0
  · rw [ho, zero_smul, zero_smul]
  · rw [estimate_eq C x o hx ho, repair_self]

theorem ideal_correction (C : Code h) (x : Batch p (4*h)) (hx : correctable C x) :
    (correcting C p).act (pureState (ready x h)) = pureState (clean p (4*h)) :=
  (correcting_tp C p).pure_of_branches (ready_norm _ _) (clean_norm _ _)
    (fun o => ⟨coefTwo C.graph x o, ideal_branch C x o hx⟩)

end LinearQFT.Factory
