import LinearQFT.Assembly.Scan

/-! The Fourier measurement in Figure 2 and the paired measurements in
Figure 5. Only the k low bits of the outcome are used at step k. -/

namespace LinearQFT.Assembly
open Circuit Matrix Inject Meter Factory Resource

variable {p m P : ℕ}

def meterStep (x : Span) (a : Word p) (i : Fin p) : Tape :=
  let w := x.get (p-1-i.val)
  [turn w (-((a.val % 2^i.val : ℕ) : Word (i.val+1))), .H w]

def meterTape (x : Span) (a : Word p) :=
  (List.finRange p).flatMap fun i : Fin p =>
    meterStep x a i ++ [.read (x.get (Fin.revPerm i).val) (bit a i)]

def checkStep (a : Row) (z : Wires p m) (i : Fin m × (Fin p ⊕ Fin p)) : Tape :=
  Sum.elim (fun _ => []) (meterStep (a i.1).2 (z i.1).2) i.2

def checkTape (a : Row) (z : Wires p m) :=
  (readOrder p m).flatMap fun i : Fin m × (Fin p ⊕ Fin p) =>
    checkStep a z i ++ [.read (Sum.elim (fun j : Fin p => (a i.1).1.get j)
      (fun j : Fin p => (a i.1).2.get (Fin.revPerm j).val) i.2)
      (Sum.elim (fun j : Fin p => bit (z i.1).1 j) (fun j : Fin p => bit (z i.1).2 j) i.2)]

theorem meter_angle (w : Wire) (k r : ℕ) :
    Emit ∅ (one w) (phaseGate (-lowAngle k r)) [turn w (-(r : Word (k+1)))] := by
  apply (Emit.phase (-(r : Word (k+1)))).change
  simp only [rotation,phaseGate,χ_neg,χ_nat,LinearQFT.turn,phase_neg,lowAngle]

theorem rev_position (i : Fin p) : (Fin.revPerm i).val = p-1-i.val := by
  change p - (i.val + 1) = _
  omega

theorem meter_ordered (x : Span) (p : ℕ) :
    Ordered (word x p) (fourierRead (le_refl p)) (List.finRange p) (meterStep x) := by
  refine ⟨Lists.fin _,fin_order _,?_,?_⟩
  · intro a i
    change Fin p at i
    change Emit ∅ (one (x.get (Fin.revPerm i).val))
      (hadamard * phaseGate (-lowAngle i.val (a.val % 2^i.val))) _
    rw [rev_position]
    exact (meter_angle _ _ _).seq Emit.H
  · intro a b i h
    change Fin p at i
    simp only [meterStep,prefix_agree a b i h]

theorem check_ordered (a : Row) (p m : ℕ) :
    Ordered (group a p m) (checkRead (le_refl p) m) (readOrder p m) (checkStep a) := by
  refine ⟨Lists.read _ _,read_order _ _ _ (pair_order p),?_,?_⟩
  · rintro z ⟨i,j|j⟩
    · exact Emit.skip
    · exact (meter_ordered (a i).2 p).emit (z i).2 j
  · rintro z v ⟨i,j|j⟩ h
    · rfl
    · exact (meter_ordered (a i).2 p).causal (z i).2 (v i).2 j
        (fun k hk => h (i,.inr k) hk)

theorem meter_correct (x : Span) (p : ℕ) : Scans (word x p) (meterRows p) (meterTape x) :=
  (meter_ordered _ _).scans

theorem checkTape_scan (a : Row) (p m : ℕ) :
    checkTape (p := p) (m := m) a =
      scan (group a p m) (checkRead (le_refl p) m).wire (readOrder p m) (checkStep a) := by
  funext z
  unfold checkTape scan
  apply congrArg (fun f => (readOrder p m).flatMap f)
  funext ⟨i,j⟩
  cases j <;> rfl

theorem check_correct (a : Row) (p m : ℕ) :
    Scans (group a p m) (readAll p m) (checkTape a) := by
  rw [checkTape_scan]; exact (check_ordered a p m).scans

theorem meter_step_budget (hp : p ≤ P) (x : Span) (a : Word p) (i : Fin p) :
    Budget P 2 (meterStep x a i) :=
  ⟨le_rfl,by simp [meterStep,Precision,turn,Pulse.precision]; omega⟩

theorem meter_budget (hp : p ≤ P) (x : Span) (a : Word p) :
    Budget P (3*p) (meterTape x a) := by
  have hh := scan_budget (x := word x p) (Lists.fin p) Fin.revPerm (meter_step_budget hp x) a
  simpa only [width_word] using hh

theorem check_budget (hp : p ≤ P) (a : Row) (z : Wires p m) :
    Budget P (3*(m*(2*p))) (checkTape a z) := by
  have h (b : Wires p m) (i : Pos (Wires p m)) : Budget P 2 (checkStep a b i) := by
    rcases i with ⟨i,j|j⟩
    · exact Budget.nil.enlarge (by decide)
    · exact meter_step_budget hp _ _ _
  have hh := scan_budget (x := group a p m) (Lists.read p m)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) Fin.revPerm)) h z
  rw [checkTape_scan]
  simpa only [wires_width] using hh

end LinearQFT.Assembly
