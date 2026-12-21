import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets

/-!
We compare the Kraus operators of two circuits on the input subspace.
Testing against every natural-valued function counts each outcome with its
multiplicity. A continuation can therefore depend on the observed outcome.
-/
noncomputable section
namespace LinearQFT.Bridge
open ConstOverheadCompile.Main Matrix QAlgorithms

abbrev AC := AdaptiveCircuit ArbGates
abbrev Col (D : Type) (w : ℕ) := Matrix (Qubits w) D ℂ

variable {w g k : ℕ} {D E I : Type} [Fintype I]

def score (A : AC w) (X : Col D w) (f : Col D w → ℕ) :=
  (A.krausList.map fun K => f (K * X)).sum

@[simp] theorem score_done (X : Col D w) (f : Col D w → ℕ) :
    score .done X f = f X := by simp [score, AdaptiveCircuit.krausList]

theorem score_gate (G : GateApp ArbGates w) (A : AC w) (X : Col D w) (f : Col D w → ℕ) :
    score (.gate G A) X f = score A (embedOp G.gate.mat G.wires * X) f := by
  simp [score, AdaptiveCircuit.krausList, Matrix.mul_assoc, Function.comp_def]

theorem score_measure (q : Fin w) (A : Bool → AC w) (X : Col D w) (f : Col D w → ℕ) :
    score (.measure q A) X f =
      ∑ b, score (A b) (AdaptiveCircuit.proj q b * X) f := by
  simp [score, AdaptiveCircuit.krausList, Matrix.mul_assoc, Function.comp_def,
    add_comm]

theorem score_mul [Fintype D] (A : AC w) (X : Col D w) (M : Matrix D E ℂ)
    (f : Col E w → ℕ) :
    score A (X * M) f = score A X (fun Y => f (Y * M)) := by
  simp [score, Matrix.mul_assoc]

/-- We can send X to Y with g gates before running any continuation. -/
def Step (X Y : Col D w) (g : ℕ) : Prop :=
  ∀ A : AC w, ∃ B : AC w, B.maxGates ≤ g + A.maxGates ∧
    ∀ f, score B X f = score A Y f

/-- Each i can have its own continuation. All continuations share a gate budget. -/
def Runs (X : Col D w) (Y : I → Col D w) (g : ℕ) : Prop :=
  ∀ (k : ℕ) (A : I → AC w), (∀ i, (A i).maxGates ≤ k) →
    ∃ B : AC w, B.maxGates ≤ g+k ∧ ∀ f, score B X f = ∑ i, score (A i) (Y i) f

variable {X Y Z : Col D w} {V : I → Col D w}

theorem Step.refl (X : Col D w) : Step X X 0 :=
  fun A => ⟨A,by simp,fun _ => rfl⟩

theorem Step.mono (h : Step X Y g) (hg : g ≤ k) : Step X Y k := by
  intro A
  obtain ⟨B,hb,hf⟩ := h A
  exact ⟨B,by omega,hf⟩

theorem Step.then (h : Step X Y g) (j : Step Y Z k) : Step X Z (g+k) := by
  intro A
  obtain ⟨B,hb,hf⟩ := j A
  obtain ⟨C,hc,he⟩ := h B
  exact ⟨C,by omega,fun f => (he f).trans (hf f)⟩

theorem Step.mul [Fintype D] (h : Step X Y g) (M : Matrix D E ℂ) :
    Step (X * M) (Y * M) g := by
  intro A
  obtain ⟨B,hb,hf⟩ := h A
  exact ⟨B,hb,fun f => by rw [score_mul,score_mul,hf]⟩

theorem Step.gate (G : GateApp ArbGates w) (h : embedOp G.gate.mat G.wires * X = Y) :
    Step X Y 1 := by
  subst Y
  exact fun A => ⟨.gate G A,le_rfl,score_gate G A X⟩

theorem Step.runs (h : Step X Y g) : Runs X (fun _ : Unit => Y) g := by
  intro k A ha
  obtain ⟨B,hb,hf⟩ := h (A ())
  exact ⟨B,hb.trans (Nat.add_le_add_left (ha ()) _),fun f => by simp [hf]⟩

theorem Runs.mono (h : Runs X V g) (hg : g ≤ k) : Runs X V k := by
  intro b A ha
  obtain ⟨B,hb,hf⟩ := h b A ha
  exact ⟨B,by omega,hf⟩

theorem Runs.mul [Fintype D] (h : Runs X V g) (M : Matrix D E ℂ) :
    Runs (X * M) (fun i => V i * M) g := by
  intro b A ha
  obtain ⟨B,hb,hf⟩ := h b A ha
  exact ⟨B,hb,fun f => by simp only [score_mul,hf]⟩

theorem Runs.rename {J : Type} [Fintype J] (h : Runs X V g) (e : J ≃ I) :
    Runs X (fun j => V (e j)) g := by
  intro b A ha
  obtain ⟨B,hb,hf⟩ := h b (fun i => A (e.symm i)) (fun _ => ha _)
  refine ⟨B,hb,fun f => ?_⟩
  rw [hf, ← e.sum_comp (fun i => score (A (e.symm i)) (V i) f)]
  simp

theorem Runs.bind {J : I → Type} [∀ i, Fintype (J i)] {U : ∀ i, J i → Col D w}
    (h : Runs X V g) (hu : ∀ i, Runs (V i) (U i) k) :
    Runs X (fun o : Σ i, J i => U o.1 o.2) (g+k) := by
  intro b A ha
  choose B hb hf using fun i => hu i b (fun j => A ⟨i,j⟩) (fun _ => ha _)
  obtain ⟨C,hc,he⟩ := h (k+b) B hb
  refine ⟨C,by omega,fun f => ?_⟩
  rw [he,Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hf i f

theorem Runs.finish (h : Runs X V g) {U : I → Col D w}
    (hu : ∀ i, Step (V i) (U i) k) : Runs X U (g+k) := by
  intro b A ha
  choose B hb hf using fun i => hu i (A i)
  obtain ⟨C,hc,he⟩ := h (k+b) B (fun i => (hb i).trans (Nat.add_le_add_left (ha i) _))
  exact ⟨C,by omega,fun f => (he f).trans (Finset.sum_congr rfl fun i _ => hf i f)⟩

theorem Runs.physical (h : Runs X V g) :
    ∃ B : AC w, B.maxGates ≤ g ∧
      (B.krausList.map (fun K => K * X)).Perm (Finset.univ.toList.map V) := by
  classical
  obtain ⟨B,hb,hf⟩ := h 0 (fun _ => .done) (fun _ => le_rfl)
  refine ⟨B,by simpa using hb,List.perm_iff_count.mpr fun M => ?_⟩
  let f := fun T : Col D w => if T = M then 1 else 0
  have count (l : List (Col D w)) : l.count M = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases hx : x = M <;> simp [ih,f,hx,add_comm]
  rw [count,count,List.map_map,List.map_map]
  change score B X f = _
  rw [hf]
  simpa only [score_done,Function.comp_def,Finset.toList_toFinset] using
    (List.sum_toFinset (fun i => f (V i)) (Finset.nodup_toList Finset.univ))

end LinearQFT.Bridge
