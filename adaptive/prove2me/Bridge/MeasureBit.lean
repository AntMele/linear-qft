import Bridge.Gates

/-! Apply a basis change, measure one wire and reset that wire to zero. -/
noncomputable section
namespace LinearQFT.Bridge
open Matrix QAlgorithms ConstOverheadCompile.Main

variable {D : Type} {w : ℕ}

/-- Column i has amplitude a i at the physical bit string p i. -/
def weighted (p : D → Qubits w) (a : D → ℂ) : Col D w :=
  Matrix.of fun z i => if z = p i then a i else 0

private def oneWire (q : Fin w) (U : Sq Bool) (hu : IsIso U) : GateApp ArbGates w :=
  let e : Qubits 1 ≃ Bool :=
    ⟨fun z => z 0, fun b _ => b, fun z => by funext i; fin_cases i; rfl, fun _ => rfl⟩
  ⟨Gate.ofMatrix1 U, ⟨Or.inl rfl, Matrix.mem_unitaryGroup_iff'.mpr (hu.coords e e).gram⟩,
    ⟨fun _ => q, fun _ _ _ => @Subsingleton.elim (Fin 1) _ _ _⟩⟩

private abbrev actWire (G : GateApp ArbGates w) := embedOp G.gate.mat G.wires

private theorem act_weighted (q : Fin w) (U : Sq Bool) (hu : IsIso U)
    (p : D → Qubits w) (a : D → ℂ) (z : Qubits w) (i : D) :
    (actWire (oneWire q U hu) * weighted p a) z i =
      if ∀ j, j ≠ q → z j = p i j then a i * U (z q) (p i q) else 0 := by
  let G := oneWire q U hu
  have hr (j : Fin w) : j ∈ Set.range G.wires ↔ j = q :=
    ⟨fun ⟨_,h⟩ => h.symm, fun h => ⟨(0 : Fin 1),h.symm⟩⟩
  change (embedOp G.gate.mat G.wires * weighted p a) z i = _
  simp only [Matrix.mul_apply, weighted, of_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, embedOp, hr]
  split
  · exact mul_comm _ _
  · exact zero_mul _

private theorem is_update (q : Fin w) (z y : Qubits w) (b : Bool) :
    z = Function.update y q b ↔ z q = b ∧ ∀ j, j ≠ q → z j = y j := by
  constructor
  · rintro rfl
    simp +contextual
  · rintro ⟨h,ho⟩
    funext j
    by_cases hj : j = q
    · simp [hj,h]
    · simp [hj,ho j hj]

private theorem project_bit (q : Fin w) (U : Sq Bool) (hu : IsIso U)
    (p : D → Qubits w) (a : D → ℂ) (b : Bool) :
    AdaptiveCircuit.proj q b * (actWire (oneWire q U hu) * weighted p a) =
      weighted (fun i => Function.update (p i) q b) (fun i => a i * U b (p i q)) := by
  ext z i
  rw [AdaptiveCircuit.proj,Matrix.diagonal_mul,act_weighted]
  by_cases hb : z q = b <;> simp [weighted, is_update, hb]

private def resetBit (q : Fin w) (b : Bool) : GateApp ArbGates w :=
  oneWire q (perm (Equiv.swap b false)) (perm_iso _)

private theorem reset_bit (q : Fin w) (p : D → Qubits w) (a : D → ℂ) (b : Bool) :
    actWire (resetBit q b) * weighted (fun i => Function.update (p i) q b) a =
      weighted (fun i => Function.update (p i) q false) a := by
  ext z i
  rw [resetBit,act_weighted]
  simp +contextual [weighted, perm, is_update, mul_ite, ← ite_and, and_comm]

theorem measure_bit (q : Fin w) (U : Sq Bool) (hu : IsIso U)
    (p : D → Qubits w) (a : D → ℂ) :
    Runs (weighted p a)
      (fun b : Bool => weighted (fun i => Function.update (p i) q false)
        (fun i => a i * U b (p i q))) 2 := by
  intro k A hA
  refine ⟨.gate (oneWire q U hu) (.measure q (fun b => .gate (resetBit q b) (A b))), ?_, ?_⟩
  · simp only [AdaptiveCircuit.maxGates]
    have := hA true
    have := hA false
    omega
  · intro f
    rw [score_gate,score_measure]
    apply Finset.sum_congr rfl
    intro b _
    rw [score_gate, ← actWire, ← actWire, project_bit, reset_bit]

end LinearQFT.Bridge
