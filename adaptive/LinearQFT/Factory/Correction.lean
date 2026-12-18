import LinearQFT.Factory.Readout

/-!
The second pass exchanges both halves of every data copy. This turns the
second label into the negative of the first label seen by the meter. Undo
the exchange, negate the recorded sums, then decode and correct both labels.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Decoder.Graph Matrix Finset

variable {p m h : ℕ}

def swapped (l : Label p) : Label p := (-l.2,-l.1)
def flipLabels (x : Batch p m) : Batch p m := fun i => swapped (x i)
def swapOne (p : ℕ) : Sq (Pair p) := perm (Equiv.prodComm _ _)
def exchange (p m : ℕ) : Sq (Wires p m) := parallel fun _ => swapOne p

theorem swap_one (l : Label p) :
    swapOne p *ᵥ labeled l = labeled (swapped l) := by
  funext ⟨r,s⟩
  rw [swapOne, perm_apply]
  simp only [labeled, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, swapped]
  congr 2
  ring

@[simp] theorem flip_twice (x : Batch p m) : flipLabels (flipLabels x) = x := by
  funext i; simp [flipLabels, swapped]

theorem exchange_labels (x : Batch p m) :
    exchange p m *ᵥ productState x = productState (flipLabels x) := by
  simp only [exchange, productState, parallel_vec, swap_one, flipLabels]

theorem exchange_iso (p m : ℕ) : IsIso (exchange p m) :=
  parallel_iso (fun _ => perm_iso _)

theorem negated (G : Graph m h) (x : Batch p m) :
    -G.sums (us (flipLabels x)) = G.sums (vs x) := by
  funext j
  simp [sums, us, vs, flipLabels, swapped, sum_neg_distrib]

def repair (e : Batch p m) : Sq (Wires p m) := parallel fun i => correct (e i)

theorem repair_iso (e : Batch p m) : IsIso (repair e) :=
  parallel_iso (fun _ => correct_iso _)

theorem repair_self (x : Batch p m) :
    repair x *ᵥ productState x = clean p m := by
  simp only [repair, productState, parallel_vec, corrected_self, clean]
  rfl

theorem repair_labels (x e : Batch p m) :
    repair e *ᵥ productState x =
      (∏ i, χ (((x i).1 - (e i).1) * (e i).2)) • productState (x-e) := by
  simp only [repair, productState, parallel_vec, corrected, bundle_smul, Pi.sub_apply]

abbrev Checks (p h : ℕ) := Wires p h × Wires p h
abbrev Input (p m h : ℕ) := Joint p m h × Wires p h

def twoReads (G : Graph m h) (p : ℕ) : Process (Input p m h) (Wires p m) :=
  ⟨Checks p h, fun o =>
    exchange p m * ((inspect G p).K o.2 * (onLeft (exchange p m) (Wires p h) *
      onLeft ((inspect G p).K o.1) (Wires p h)))⟩

theorem twoReads_tp (G : Graph m h) (p : ℕ) : (twoReads G p).TP := by
  intro x
  let V := onLeft (exchange p m) (Wires p h)
  let Y (o : Wires p h) := onLeft ((inspect G p).K o) (Wires p h) *ᵥ x
  have he (y : Ket (Wires p m)) : len (exchange p m *ᵥ y) = len y := exchange_iso _ _ _
  have hv : IsIso V := (exchange_iso _ _).onLeft _
  have hr (y : Ket (Joint p m h)) :
      ∑ o : Wires p h, len ((inspect G p).K o *ᵥ y)^2 = len y^2 := inspect_tp G p y
  unfold twoReads
  simp only [Fintype.sum_prod_type, ← mulVec_mulVec, he, hr]
  change ∑ o : Wires p h, len (V *ᵥ Y o)^2 = _
  simp only [hv _]
  exact (inspect_tp G p).withRef (Wires p h) x

def ready (x : Batch p m) (h : ℕ) : Ket (Input p m h) :=
  pairKet (pairKet (productState x) (clean p h)) (clean p h)

@[simp] theorem ready_norm (x : Batch p m) (h : ℕ) : len (ready x h) = 1 := by
  simp [ready, pair_len]

def coefTwo (G : Graph m h) (x : Batch p m) (o : Checks p h) :=
  readCoef (phaseLabels (G.sums (us x))) o.1 *
    readCoef (phaseLabels (G.sums (us (flipLabels x)))) o.2

theorem twoReads_clean (G : Graph m h) (x : Batch p m) (o : Checks p h) :
    (twoReads G p).K o *ᵥ ready x h = coefTwo G x o • productState x := by
  simp only [twoReads, ready, ← mulVec_mulVec, left_product, inspect_clean,
    mulVec_smul, exchange_labels, pair_smul_left, flip_twice, smul_smul, coefTwo]

theorem twoReads_record (G : Graph m h) (x : Batch p m) (o : Checks p h)
    (hn : coefTwo G x o ≠ 0) :
    recorded o.1 = G.sums (us x) ∧ -recorded o.2 = G.sums (vs x) := by
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
  have hu : recorded o.1 = G.sums (us x) := recorded_eq ha
  have hv : recorded o.2 = G.sums (us (flipLabels x)) := recorded_eq hb
  exact ⟨hu, by rw [hv, negated]⟩

end LinearQFT.Factory
