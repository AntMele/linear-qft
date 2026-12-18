import LinearQFT.Circuit.Modular

/-!
Run independent coherent circuits in sequence. Workspace can be reused
between entries, while the original registers remain present throughout.
-/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Finset

variable {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
variable {P g a k b m : ℕ}

omit [Reg A] [Reg B] in
theorem separate_entry (U : Sq A) (V : Sq B) (i j : A) (r s : B) :
    (onRight A V * onLeft U B) (i,r) (j,s) = U i j * V r s := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [onRight_apply, onLeft_apply, mul_ite, mul_comm]

theorem Gates.array (U : Fin m → Sq A) (h : ∀ i, Gates P (U i) g a) :
    Gates P (parallel U) (m*g) a := by
  induction m with
  | zero =>
    have he : U = (fun _ => 1) := funext (fun i => Fin.elim0 i)
    rw [he, parallel_one, zero_mul]
    exact Gates.skip.mono le_rfl (Nat.zero_le _)
  | succ m ih =>
    let V := fun i : Fin m => U i.succ
    have hc := (((ih V (fun i => h i.succ)).right A).mul
      ((h 0).left (Fin m → A))).view (Wiring.cons A m)
    rw [Nat.succ_mul]
    refine (hc.congr ?_).mono le_rfl (max_self _).le
    ext x y
    change (onRight A (parallel V) * onLeft (U 0) (Fin m → A))
      (x 0, fun i => x i.succ) (y 0, fun i => y i.succ) = ∏ i, U i (x i) (y i)
    rw [separate_entry, Fin.prod_univ_succ]
    rfl

/-- Cost of preparing a vector once its wires have been reset. -/
def Ready (P : ℕ) (v : Ket A) (g a : ℕ) : Prop :=
  ∃ U : Sq A, Gates P U g a ∧ U *ᵥ basis (zeros A) = v

omit [Reg A] [Reg B] [Fintype A] [Fintype B] in
theorem basis_pair (x : A) (y : B) : basis (x,y) = pairKet (basis x) (basis y) := by
  funext ⟨i,j⟩
  by_cases h : i = x <;> simp [pairKet,h]

omit [Reg A] [Fintype A] in
theorem basis_array (x : Fin m → A) : basis x = bundle (fun i => basis (x i)) := by
  funext y
  by_cases h : y = x
  · subst y; simp [bundle]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    rw [basis_apply, if_neg h]
    exact (prod_eq_zero (mem_univ i) (by simp [hi] : basis (x i) (y i) = 0)
      (f := fun j => basis (x j) (y j))).symm

namespace Ready

variable {v : Ket A} {w : Ket B}

theorem mono (h : Ready P v g a) (hg : g ≤ k) (ha : a ≤ b) : Ready P v k b := by
  obtain ⟨U,hu,he⟩ := h
  exact ⟨U, hu.mono hg ha, he⟩

theorem norm (h : Ready P v g a) : len v = 1 := by
  obtain ⟨U,hu,rfl⟩ := h
  rw [hu.iso, len_basis]

theorem thenGate (h : Ready P v g a) {V : Sq A} (hv : Gates P V k b) :
    Ready P (V *ᵥ v) (k+g) (max b a) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨_,hv.mul hu,(mulVec_mulVec _ _ _).symm⟩

theorem pair (h : Ready P v g a) (hw : Ready P w k b) :
    Ready P (pairKet v w) (k+g) (max b a) := by
  obtain ⟨U,hu,hx⟩ := h
  obtain ⟨V,hv,hy⟩ := hw
  refine ⟨_, (hv.right A).mul (hu.left B), ?_⟩
  rw [zeros_prod, basis_pair, ← mulVec_mulVec, left_product, right_product, hx, hy]

theorem array (v : Fin m → Ket A) (h : ∀ i, Ready P (v i) g a) :
    Ready P (bundle v) (m*g) a := by
  choose U hu he using h
  refine ⟨_, Gates.array U hu, ?_⟩
  rw [zeros_array, basis_array, parallel_vec]
  simp only [he]

end Ready

theorem word_wire (p : ℕ) : Wiring (bitsEquiv p) := by
  rintro ⟨i,j⟩
  exact ⟨i, fun _ => rfl⟩

theorem plus_cost (p : ℕ) : Ready P (plus p) p 0 := by
  have hc := (Gates.array (P := P) (fun _ : Fin p => hadamard) (fun _ => Gates.H)).view
    (word_wire p)
  rw [mul_one] at hc
  refine ⟨_,hc,?_⟩
  funext x
  rw [mul_basis, zeros_word]
  change ∏ i : Fin p, hadamard (bit x i) (bit (0 : Word p) i) = sc p
  simp [hadamard, sc_digits p]

end LinearQFT.Circuit
