import LinearQFT.Circuit.Program

/-! Composition rules for programs with branch labels. Changing the names
of the labels preserves the Kraus operators branch by branch. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix

variable {A B C : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] {P g s r k t u a : ℕ} {F : Process A B} {G : Process B C}

namespace Program

theorem outcomes (h : Program P F g s r) : Nonempty F.Outcome := by
  by_contra hn
  haveI : IsEmpty F.Outcome := not_nonempty_iff.mp hn
  have hh := h.tp (basis (zeros A))
  simp at hh

theorem fits (h : Program P F g s r) : width A ≤ s ∧ width B ≤ s := by
  induction h with
  | coherent => omega
  | reset => simp
  | read => simp
  | bind hf _ ih ih' =>
    obtain ⟨o⟩ := hf.outcomes
    exact ⟨ih.1.trans (le_max_left _ _), (ih' o).2.trans (le_max_right _ _)⟩
  | coins _ ih => exact ih (Classical.arbitrary _)
  | left _ _ ih => simp only [width_prod]; omega
  | @view A B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ out inp _ _ ih =>
    rw [eq_width inp, eq_width out]; exact ih
  | rename _ _ _ ih => exact ih
  | mono _ _ _ _ ih => omega

def before (U : Op A B) (G : Process B C) : Process A C :=
  ⟨G.Outcome, fun o => G.K o * U⟩

def after (F : Process A B) (V : F.Outcome → Op B C) : Process A C :=
  ⟨F.Outcome, fun o => V o * F.K o⟩

def chain (F : Process A B) (G : Process B C) : Process A C :=
  ⟨F.Outcome × G.Outcome, fun o => G.K o.2 * F.K o.1⟩

theorem pre {U : Op A B} (h : Program P (Process.single U) g s r) (hg : Program P G k t u) :
    Program P (before U G) (g+k) (max s t) (r+u) :=
  (h.seq hg).rename (((Equiv.uniqueProd G.Outcome Unit).symm).trans
    (Equiv.sigmaEquivProd _ _).symm) (fun _ => rfl)

theorem post (hf : Program P F g s r) {V : F.Outcome → Op B C}
    (h : ∀ o, Program P (Process.single (V o)) k t u) :
    Program P (after F V) (g+k) (max s t) (r+u) :=
  (hf.bind (G := fun o => Process.single (V o)) h).rename
    (Equiv.sigmaUnique F.Outcome (fun _ => Unit)).symm (fun _ => rfl)

theorem joint (hf : Program P F g s r) (hg : Program P G k t u) :
    Program P (chain F G) (g+k) (max s t) (r+u) :=
  (hf.seq hg).rename (Equiv.sigmaEquivProd F.Outcome G.Outcome).symm (fun _ => rfl)

theorem single_mul {U : Op A B} {V : Op B C} (h : Program P (Process.single U) g s r)
    (hv : Program P (Process.single V) k t u) :
    Program P (Process.single (V * U)) (g+k) (max s t) (r+u) := h.pre hv

theorem layout {e : A ≃ B} (he : Wiring e) :
    Program P (Process.single (perm e)) 0 (width B) 0 := by
  have hm : (1 : Sq B).submatrix (Equiv.refl B) e = perm e := by
    ext i j; simp [perm, Matrix.one_apply]
  have hc := (coherent (Gates.skip (P := P))).view (Wiring.refl B) he
  rw [← hm]
  exact hc

theorem append {v : Ket B} (hv : Ready P v g a) :
    Program P (Process.single (appendKet A v)) (width B+g) (width A+width B+a) 0 := by
  obtain ⟨U,hu,hx⟩ := hv
  have he : onRight A U * zeroIn A B = appendKet A v := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, zeroIn, append_product, right_product, hx, append_product]
  rw [← he]
  exact ((reset _ _).single_mul (coherent (hu.right A))).mono le_rfl
    (by rw [width_prod]; omega) le_rfl

theorem prepend {v : Ket B} (hv : Ready P v g a) :
    Program P (Process.single (prependKet A v)) (width B+g) (width A+width B+a) 0 := by
  have he : (appendKet A v).submatrix (Equiv.prodComm _ _) (Equiv.refl A) = prependKet A v := by
    ext ⟨i,j⟩ k; rfl
  rw [← he]
  exact (append hv).view (Wiring.comm _ _) (Wiring.refl _)

end Program
end LinearQFT.Circuit
