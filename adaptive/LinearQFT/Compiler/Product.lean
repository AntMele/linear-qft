import LinearQFT.Compiler.SingleState

/-! Prepare a product of approximate phase states, charging each state and each source of error once. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Compiled
variable {d e : ℝ}

theorem exact (h : Runtime F (fun _ => g)) : Compiled F g 0 :=
  ⟨_,h,Process.DiamondLE.refl _⟩

theorem single_mul {U : Op A B} {V : Op B C} (h : Compiled (Process.single U) g d)
    (k' : Compiled (Process.single V) k e) (hv : IsIso V) :
    Compiled (Process.single (V*U)) (g+k) (d+e) := by
  obtain ⟨J,hJ,h₁⟩ := h
  obtain ⟨K,hK,h₂⟩ := k'
  have he : ((Process.single U).seq (Process.single V)).DiamondLE
      (Process.single (V*U)) 0 := by
    apply Process.DiamondLE.of_eq
    intro X
    simp [Process.seq_act,Matrix.mul_assoc]
  have ht := (h₁.seq h₂ hJ.tp (Process.TP.single hv)).triangle he
  rw [add_zero] at ht
  exact ⟨_,hJ.seq hK,ht⟩

theorem wire {U : Op A B} (h : Compiled (Process.single U) g d)
    {f : B ≃ C} (hf : Wiring f) :
    Compiled (Process.single (perm f * U)) g d := by
  simpa only [add_zero] using h.single_mul (exact (Runtime.layout hf)) (perm_iso f)

end Compiled

structure Prepared (v : Ket B) (g : ℕ) (d : ℝ) : Prop where
  unit : len v = 1
  cost : ∀ (A : Type) [Reg A] [Fintype A] [DecidableEq A],
    Compiled (Process.single (appendKet A v)) g d

namespace Prepared
variable {x : Ket B} {y : Ket C} {d e : ℝ}

theorem pair (h : Prepared x g d) (h' : Prepared y k e) :
    Prepared (pairKet x y) (g+k) (d+e) := by
  refine ⟨by rw [pair_len,h.unit,h'.unit,one_mul],?_⟩
  intro A _ _ _
  have hx := ((h.cost A).single_mul (h'.cost (A × B)) (append_iso h'.unit)).wire
    (Wiring.assoc A B C)
  have he : perm (Equiv.prodAssoc A B C) * (appendKet (A × B) y * appendKet A x) =
      appendKet A (pairKet x y) := by
    ext ⟨a,b,c⟩ i
    rw [perm_mul]
    change (appendKet (A × B) y * appendKet A x) ((a,b),c) i = _
    rw [append_apply]
    simp [appendKet,pairKet,mul_comm]
  rw [he] at hx
  exact hx

theorem view (h : Prepared x g d) {f : C ≃ B} (hf : Wiring f)
    (hy : ∀ i, y i = x (f i)) : Prepared y g d := by
  have he : y = fun i => x (f i) := funext hy
  refine ⟨by rw [he,len_reindex,h.unit],?_⟩
  intro A _ _ _
  have hx := (h.cost A).wire ((Wiring.refl A).prod hf.symm)
  have hu : perm (Equiv.prodCongr (Equiv.refl A) f.symm) * appendKet A x =
      appendKet A y := by
    ext ⟨a,c⟩ i
    rw [perm_mul]
    change appendKet A x (a,f c) i = _
    simp [appendKet,hy]
  rw [hu] at hx
  exact hx

end Prepared

end LinearQFT.Compiler
