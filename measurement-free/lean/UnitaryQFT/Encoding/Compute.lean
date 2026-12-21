import LinearQFT.Circuit.Modular
import LinearQFT.Circuit.Network

/-! Reversible evaluation of arithmetic expressions.

A computed value can be used as an input to any subsequent operation on a
separate target. We keep the original input available throughout. This
lets each addition be evaluated once and undone once, even in a deeply
nested composition. Both the gate and scratch bounds include uncomputation.
-/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit

variable {X Y Z : Type} [Reg X] [Reg Y] [Reg Z] {a b : ℕ}

theorem projPair {f : X → Y} {g : X → Z} (hf : Projection f) (hg : Projection g) :
    Projection (fun x => (f x,g x)) := by
  rintro (i|i)
  · exact hf i
  · exact hg i

def useOn {M T : Type} (F : M → T → T) (z : M × T) := (z.1, F z.1 z.2)

/-- The circuit may read the value and the original source by projection.
Only the target T may be changed. The same bound applies to gates and
temporary qubits. -/
def Computes (f : X → Y) (c : ℕ) : Prop :=
  ∀ (M : Type) [Reg M] [Fintype M] [DecidableEq M] (p : M → X), Projection p →
  ∀ (T : Type) [Reg T] [Fintype T] [DecidableEq T] (F : M → Y → T → T) (k : ℕ),
    (∀ (D : Type) [Reg D] [Fintype D] [DecidableEq D] (h : D → M) (q : D → Y),
      Projection h → Projection q →
      Reversible 3 (useOn fun d => F (h d) (q d)) k k) →
    Reversible 3 (useOn fun x => F x (f (p x))) (k+c) (k+c)

namespace Computes

theorem proj {f : X → Y} (hf : Projection f) : Computes f 0 := by
  intro M _ _ _ p hp T _ _ _ F k h
  exact h M id (fun x => f (p x)) (Projection.self M) (hf.comp hp)

theorem mono {f : X → Y} (hf : Computes f a) (h : a ≤ b) : Computes f b := by
  intro M _ _ _ p hp T _ _ _ F k hh
  exact (hf M p hp T F k hh).mono (by omega) (by omega)

theorem seq {f : X → Y} {g : Y → Z} (hf : Computes f a) (hg : Computes g b) :
    Computes (fun x => g (f x)) (a+b) := by
  intro M _ _ _ p hp T _ _ _ F k h
  rw [show k+(a+b) = k+b+a by omega]
  apply hf M p hp T (fun x y => F x (g y)) (k+b)
  intro D _ _ _ u v hu hv
  apply hg D v hv T (fun d z => F (u d) z) k
  intro D' _ _ _ u' v' hu' hv'
  exact h D' _ v' (hu.comp hu') hv'

theorem pair {f : X → Y} {g : X → Z} (hf : Computes f a) (hg : Computes g b) :
    Computes (fun x => (f x,g x)) (a+b) := by
  intro M _ _ _ p hp T _ _ _ F k h
  rw [show k+(a+b) = k+b+a by omega]
  apply hf M p hp T (fun x y => F x (y,g (p x))) (k+b)
  intro D _ _ _ u v hu hv
  apply hg D _ (hp.comp hu) T (fun d z => F (u d) (v d,z)) k
  intro D' _ _ _ u' v' hu' hv'
  exact h D' _ _ (hu.comp hu') (projPair (hv.comp hu') hv')

theorem map {f : X → Y} {g : Y → Z} (hf : Computes f a) (hg : Projection g) :
    Computes (fun x => g (f x)) a := hf.seq (.proj hg)

theorem pre {f : X → Y} {g : Y → Z} (hg : Computes g b) (hf : Projection f) :
    Computes (fun x => g (f x)) b := by simpa using (proj hf).seq hg

end Computes

def addBudget (s : ℕ) := 181*s+4

/-- Two additions put the desired sum on a fresh word. The reverse
circuit clears that word as soon as the target operation is finished. -/
theorem sum_words {s : ℕ} {u v : X → Word s} (hu : Projection u) (hv : Projection v) :
    Computes (fun x => u x + v x) (addBudget s) := by
  intro M _ _ _ p hp T _ _ _ F k h
  have ha := projected_add (P := 3) le_rfl (hu.comp hp)
  have hb := projected_add (P := 3) le_rfl (hv.comp hp)
  let A (x : M) := u (p x) + v (p x)
  have hadd : Reversible 3 (useOn (fun x : M => fun y => y + A x)) (90*s+2) (s+1) := by
    refine ((ha.seq hb).mono (by omega) (by omega)).change ?_
    rintro ⟨x,y⟩
    simp [A, useOn, add_assoc]
  have hsub : Reversible 3 (useOn (fun x : M => fun y => y - A x)) (90*s+2) (s+1) := by
    apply hadd.inverse
    intro z
    simp [useOn]
  have hmid := h (M × Word s) Prod.fst Prod.snd Projection.fst Projection.snd
  have hfull := ((((hadd.left T).seq hmid).seq (hsub.left T)).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := useOn (fun x => F x (u (p x) + v (p x)))) hfull ?_).mono ?_ ?_
  · rintro ⟨x,t⟩
    change ((x,F x (zeros (Word s) + A x) t), zeros (Word s) + A x - A x) = _
    simp [useOn, A]
  · rw [width_word]
    unfold addBudget
    omega
  · rw [width_word]
    unfold addBudget
    omega

end UnitaryQFT.Encoding
