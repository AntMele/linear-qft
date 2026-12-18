import LinearQFT.Compiler.Basis
import LinearQFT.Circuit.Operations

/-!
Worst-branch Clifford+T cost. The cost before a measurement can depend on
older outcomes. Each continuation gets its own cost function. A uniform
word is a string of independent fair coins. We charge three instructions
per bit, allowing reset, Hadamard and measurement.
-/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

def draw (A I : Type) [DecidableEq A] [Fintype I] [Nonempty I] : Process A A :=
  ⟨I,fun i => (Real.sqrt ((Law.uniform I).mass i) : ℂ) • (1 : Sq A)⟩

theorem draw_tp (A I : Type) [Fintype A] [DecidableEq A] [Fintype I] [Nonempty I] :
    (draw A I).TP := by
  intro x
  simp only [draw,smul_mulVec,one_mulVec,len_smul,mul_pow,Process.weight_squared,
    ← sum_mul,Law.total,one_mul]

inductive Runtime : {A B : Type} → [Reg A] → [Fintype A] → [DecidableEq A] →
    [Reg B] → [Fintype B] → [DecidableEq B] → (F : Process A B) → (F.Outcome → ℕ) → Prop
  | coherent {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U : Sq A} {g : ℕ}
      (h : Discrete U g) : Runtime (Process.single U) (fun _ => g)
  | reset (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B] :
      Runtime (Process.single (zeroIn A B)) (fun _ => width B)
  | read (A B : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B] :
      Runtime (readRight A B) (fun _ => width B)
  | sample (A I : Type) [Reg A] [Fintype A] [DecidableEq A] [Reg I] [Fintype I] [Nonempty I] :
      Runtime (draw A I) (fun _ => 3*width I)
  | bind {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] {F : Process A B} {G : F.Outcome → Process B C}
      {g : F.Outcome → ℕ} {u : ∀ i, (G i).Outcome → ℕ}
      (hf : Runtime F g) (hg : ∀ i, Runtime (G i) (u i)) :
      Runtime (F.bind G) (fun j => g j.1 + u j.1 j.2)
  | left {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F : Process A B} {g : F.Outcome → ℕ} (h : Runtime F g)
      (C : Type) [Reg C] [Fintype C] [DecidableEq C] : Runtime (F.withRef C) g
  | view {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
      {F : Process A B} {g : F.Outcome → ℕ} (h : Runtime F g) {out : D ≃ B} {inp : C ≃ A}
      (ho : Wiring out) (hi : Wiring inp) : Runtime (F.coords out inp) g
  | rename {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F G : Process A B} {g : F.Outcome → ℕ} (h : Runtime F g) (e : G.Outcome ≃ F.Outcome)
      (hk : ∀ i, G.K i = F.K (e i)) : Runtime G (fun i => g (e i))
  | mono {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {F : Process A B} {g k : F.Outcome → ℕ} (h : Runtime F g)
      (hg : ∀ i, g i ≤ k i) : Runtime F k

namespace Runtime

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {F : Process A B} {g : F.Outcome → ℕ}

theorem tp (h : Runtime F g) : F.TP := by
  induction h with
  | coherent h => exact Process.TP.single h.iso
  | reset => exact Process.TP.single zeroIn_iso
  | read => exact readRight_tp
  | sample => exact draw_tp _ _
  | bind _ _ ih ih' => exact ih.bind ih'
  | left _ _ ih => exact ih.withRef _
  | view _ _ _ ih => exact ih.coords _ _
  | rename _ e hk ih =>
    intro x
    simp only [hk]
    exact (e.sum_comp _).trans (ih x)
  | mono _ _ ih => exact ih

theorem seq (hf : Runtime F g) {G : Process B C} {k : G.Outcome → ℕ} (hg : Runtime G k) :
    Runtime (F.seq G) (fun i => g i.1+k i.2) :=
  hf.bind (G := fun _ => G) (u := fun _ => k) (fun _ => hg)

theorem right (h : Runtime F g) (C : Type) [Reg C] [Fintype C] [DecidableEq C] :
    Runtime (F.afterLeft C) g :=
  (h.left C).view (Wiring.comm _ _) (Wiring.comm _ _)

end Runtime
end LinearQFT.Compiler
