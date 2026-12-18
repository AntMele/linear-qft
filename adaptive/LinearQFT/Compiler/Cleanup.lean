import LinearQFT.Compiler.Views

/-! Restoring temporary qubits by measuring them, including all outcomes in the cost. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Sim

/-- All the physical outcomes are retained. The bound on the successful
mass uses only the distinguished outcome, where the original operation
was already the desired isometry. -/
theorem select (h : Sim S F g r) (i : F.Outcome) :
    Sim S (Process.single (F.K i)) g r := by
  classical
  intro s t
  obtain ⟨a,ha⟩ := h s t
  let b : Refinement S (Process.single (F.K i)) :=
    { J := fun _ => a.process.Outcome
      op := fun _ j => a.op j.1 j.2
      coeff := fun _ j => if j.1 = i then a.coeff j.1 j.2 else 0
      next := fun _ j => a.next j.1 j.2
      left := fun _ j => a.left j.1 j.2 }
  let e : b.process.Outcome ≃ a.process.Outcome :=
    (Equiv.sigmaEquivProd Unit a.process.Outcome).trans (Equiv.uniqueProd _ _)
  refine ⟨b,ha.physical.rename (G := b.process) e (fun _ => rfl),
    fun _ j => ha.budget j.1 j.2,?_,?_⟩
  · rintro _ ⟨k,j⟩ hj
    by_cases hk : k = i
    · subst k
      simp only [b,ite_true,Process.single] at hj ⊢
      exact ha.exact _ _ hj
    · simp [b,hk] at hj
  · intro l
    have hh := ha.moment i
    constructor
    · exact fun _ => sq_nonneg _
    · change ∑ j : (Σ k, a.J k), ‖if j.1 = i then a.coeff j.1 j.2 else (0:ℂ)‖^2 ≤ 1
      rw [Fintype.sum_sigma,sum_eq_single i]
      · simpa only [ite_true,Refinement.mass] using hh.total
      · intro k _ hki
        simp [hki]
      · simp
    · have he (f : a.process.Outcome → ℝ) :
          ∑ j, b.mass l j * f j = ∑ j, a.mass i j * f ⟨i,j⟩ := by
        change ∑ j : (Σ k, a.J k), ‖if j.1 = i then a.coeff j.1 j.2 else (0:ℂ)‖^2 * f j = _
        rw [Fintype.sum_sigma,sum_eq_single i]
        · simp [Refinement.mass]
        · intro k _ hki
          simp [hki]
        · simp
      have hh' := he (fun _ => 1)
      simp only [mul_one] at hh'
      rw [hh',he (b.value l)]
      exact hh.bound

theorem clean {U : Sq A} {V : Sq (A × B)} (h : Sim S (Process.single V) g r)
    (hu : V * zeroIn A B = zeroIn A B * U) :
    Sim S (Process.single U) (width B+g+width B) r := by
  have hh := ((fixed (S := S) (Runtime.reset A B)).single_mul h).pre (fixed (Runtime.read A B))
  have hk : (Program.before (V * zeroIn A B) (readRight A B)).K (zeros B) = U := by
    change (readRight A B).K (zeros B) * (V * zeroIn A B) = _
    rw [hu]
    ext i j
    rw [readRight_mul,zeroIn,append_apply]
    simp [basis]
  rw [zero_add,add_zero] at hh
  simpa only [hk] using hh.select (zeros B)

end Sim

end LinearQFT.Compiler
