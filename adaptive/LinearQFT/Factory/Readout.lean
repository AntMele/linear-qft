import LinearQFT.Factory.Network
import LinearQFT.Implementation.Transfer

/-!
Figure 5(a). A computational measurement on the first half and the adaptive
Fourier measurement on the other half reveal t−r. No nonzero branch gives
a different value. This also characterizes readout of nonideal checks.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Decoder.Graph Matrix Finset

variable {p m h : ℕ}

def readOne (p : ℕ) : Sq (Pair p) := onRight (Word p) (Inject.meterRows p)

theorem readOne_iso (p : ℕ) : IsIso (readOne p) := by
  rw [readOne, Inject.rows_eq]
  exact (iqft_iso p).onRight _

theorem fixed_first (l : Label p) (r : Word p) :
    (fun x => labeled l (r,x)) =
      (sc p * χ (-l.2*r)) • (qft p *ᵥ basis (r+l.1)) := by
  funext x
  rw [Pi.smul_apply, smul_eq_mul, mul_basis]
  dsimp only
  rw [qft_apply, mul_mul_mul_comm, sc_mul, ← χ_add]
  simp only [labeled, invM]
  congr 2
  ring

theorem measured (l : Label p) (r t : Word p) :
    (readOne p *ᵥ labeled l) (r,t) =
      if t-r = l.1 then sc p * χ (-l.2*r) else 0 := by
  rw [readOne, Inject.rows_eq, onRight_mulVec, fixed_first, mulVec_smul, mulVec_mulVec,
    qft_gram, one_mulVec, Pi.smul_apply, smul_eq_mul, basis_apply]
  simp only [sub_eq_iff_eq_add', mul_ite, mul_one, mul_zero]

theorem check_probability (l : Label p) (r : Word p) :
    ‖(readOne p *ᵥ labeled l) (r,r+l.1)‖^2 = ((2:ℝ)^p)⁻¹ := by
  simp [measured, norm_sc_sq]

def readAll (p h : ℕ) : Sq (Wires p h) := parallel fun _ => readOne p
def recorded (o : Wires p h) (j : Fin h) := (o j).2 - (o j).1

def readCoef (c : Batch p h) (o : Wires p h) : ℂ :=
  ∏ j, if recorded o j = (c j).1 then sc p * χ (-(c j).2 * (o j).1) else 0

theorem readAll_iso (p h : ℕ) : IsIso (readAll p h) :=
  parallel_iso (fun _ => readOne_iso _)

theorem measured_all (c : Batch p h) (o : Wires p h) :
    (readAll p h *ᵥ productState c) o = readCoef c o := by
  rw [readAll, productState, parallel_vec]
  apply prod_congr rfl
  intro j _
  exact measured _ _ _

theorem recorded_eq {c : Batch p h} {o : Wires p h} (hn : readCoef c o ≠ 0) :
    recorded o = us c := by
  funext j
  by_contra he
  apply hn
  exact prod_eq_zero (mem_univ j) (if_neg he)

def inspect (G : Graph m h) (p : ℕ) : Process (Joint p m h) (Wires p m) :=
  ⟨Wires p h, fun o => (readRight (Wires p m) (Wires p h)).K o *
    (onRight (Wires p m) (readAll p h) * network p G.interactions)⟩

theorem inspect_tp (G : Graph m h) (p : ℕ) : (inspect G p).TP := by
  intro x
  let V := onRight (Wires p m) (readAll p h) * network p G.interactions
  have he : IsIso V := ((readAll_iso _ _).onRight _).mul (network_iso _ _)
  change (∑ o : Wires p h, len (((readRight (Wires p m) (Wires p h)).K o * V) *ᵥ x)^2) = _
  simp only [← mulVec_mulVec]
  exact (readRight_tp (A := Wires p m) (B := Wires p h) (V *ᵥ x)).trans
    (congrArg (· ^ 2) (he x))

theorem inspect_labels (G : Graph m h) (x : Batch p m) (c : Batch p h) (o : Wires p h) :
    (inspect G p).K o *ᵥ pairKet (productState x) (productState c) =
      readCoef (checkAfter G.interactions x c) o • productState (dataAfter G.interactions x c) := by
  simp only [inspect, ← mulVec_mulVec, network_labels, right_product, read_product, measured_all]

/-- Lemma IV.3. Reading out the ideal checks leaves the labeled batch unchanged. -/
theorem inspect_clean (G : Graph m h) (x : Batch p m) (o : Wires p h) :
    (inspect G p).K o *ᵥ pairKet (productState x) (clean p h) =
      readCoef (phaseLabels (G.sums (us x))) o • productState x := by
  rw [clean, inspect_labels, data_clean, check_clean]

theorem inspect_support (G : Graph m h) (x : Batch p m) (o : Wires p h)
    (hn : (inspect G p).K o *ᵥ pairKet (productState x) (clean p h) ≠ 0) :
    recorded o = G.sums (us x) := by
  rw [inspect_clean] at hn
  have he : readCoef (phaseLabels (G.sums (us x))) o ≠ 0 := by
    intro hz; rw [hz, zero_smul] at hn; contradiction
  exact recorded_eq he

end LinearQFT.Factory
