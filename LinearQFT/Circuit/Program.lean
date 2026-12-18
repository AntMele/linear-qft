import LinearQFT.Circuit.FourierReadout

/-!
Cost certificates for adaptive circuits in Section II. The indices count
elementary quantum operations, maximum simultaneous qubits including the
data, and independent fair bits. A uniform budget must hold for *every*
continuation, even for outcomes of probability zero. The parameter P bounds
the dyadic denominator exponent of all phase gates.

Views and disjoint register groupings record which physical wires are used.
They are restricted to actual bit permutations. The final placement of
the data on the input wires is charged separately. Classical computation
of branches and of the instruction stream is treated separately.
-/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Finset

def measureRight (A : Type) [Fintype A] [DecidableEq A] {B : Type} [Fintype B] [DecidableEq B]
    (V : Sq B) : Process (A × B) A :=
  ⟨B, fun o => (readRight A B).K o * onRight A V⟩

inductive Program (P : ℕ) :
    {A B : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    [Reg B] → [Fintype B] → [DecidableEq B] → Process A B → ℕ → ℕ → ℕ → Prop
  | coherent {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g a : ℕ}
      (h : Gates P U g a) : Program P (Process.single U) g (width A+a) 0
  | reset (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B] :
      Program P (Process.single (zeroIn A B)) (width B) (width A + width B) 0
  | read (A : Type) {B : Type} [Reg A] [Fintype A] [DecidableEq A]
      [Reg B] [Fintype B] [DecidableEq B] {V : Sq B} {g : ℕ} (h : Readout P V g) :
      Program P (measureRight A V) ((g+1)*width B) (width A + width B) 0
  | bind {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] {F : Process A B} {G : F.Outcome → Process B C}
      {g s r k t u : ℕ} (hf : Program P F g s r) (hg : ∀ o, Program P (G o) k t u) :
      Program P (F.bind G) (g+k) (max s t) (r+u)
  | coins {A B I : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg I] [Fintype I] [Nonempty I] {F : I → Process A B} {g s r : ℕ}
      (hf : ∀ i, Program P (F i) g s r) :
      Program P (Process.mix (Law.uniform I) F) g s (width I + r)
  | left {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F : Process A B} {g s r : ℕ} (hf : Program P F g s r)
      (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
      Program P (F.withRef C) g (s + width C) r
  | view {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
      {F : Process A B} {g s r : ℕ} (hf : Program P F g s r) {out : D ≃ B} {inp : C ≃ A}
      (ho : Wiring out) (hi : Wiring inp) : Program P (F.coords out inp) g s r
  | rename {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F G : Process A B} {g s r : ℕ} (hf : Program P F g s r)
      (e : G.Outcome ≃ F.Outcome) (hk : ∀ i, G.K i = F.K (e i)) : Program P G g s r
  | mono {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F : Process A B} {g s r k t u : ℕ} (hf : Program P F g s r)
      (hg : g ≤ k) (hs : s ≤ t) (hr : r ≤ u) : Program P F k t u

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {P g s r k t u : ℕ} {F : Process A B} {G : Process B C}

omit [Reg A] in
theorem read_tp {V : Sq B} (h : Readout P V g) : (measureRight A V).TP := by
  intro x
  simp only [measureRight, ← mulVec_mulVec]
  exact (readRight_tp (A := A) (B := B) (onRight A V *ᵥ x)).trans
    (congrArg (· ^ 2) (h.iso.onRight A x))

theorem Program.tp (h : Program P F g s r) : F.TP := by
  induction h with
  | coherent h => exact Process.TP.single h.iso
  | reset => exact Process.TP.single zeroIn_iso
  | read _ h => exact read_tp h
  | bind _ _ ih ih' => exact ih.bind ih'
  | coins _ ih => exact Process.TP.mix _ ih
  | left _ _ ih => exact ih.withRef _
  | view _ _ _ ih => exact ih.coords _ _
  | rename _ e hk ih =>
    intro x
    simp only [hk]
    exact (e.sum_comp _).trans (ih x)
  | mono _ _ _ _ ih => exact ih

theorem Program.seq (hf : Program P F g s r) (hg : Program P G k t u) :
    Program P (F.seq G) (g+k) (max s t) (r+u) := hf.bind (fun _ => hg)

theorem Program.right (hf : Program P F g s r) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Program P (F.afterLeft C) g (s+width C) r :=
  (hf.left C).view (Wiring.comm _ _) (Wiring.comm _ _)

end LinearQFT.Circuit
