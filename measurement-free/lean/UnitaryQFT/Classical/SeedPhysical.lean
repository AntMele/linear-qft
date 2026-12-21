import UnitaryQFT.Classical.SeedBound
import UnitaryQFT.Classical.GateList
import UnitaryQFT.Synthesis.Direct

/-! The two-word table uses the physical wire order for a compiled
product phase. An input and output with clean work registers select
one diagonal entry of the initialized circuit. -/
noncomputable section
namespace UnitaryQFT.Preprocessing.Seed
open LinearQFT LinearQFT.Circuit Twirl Shifts Matrix
open scoped Matrix.Norms.L2Operator
variable {s w a g : ℕ}

def order (s w : ℕ) : Pos (Shift s × Word w) ≃ Fin (s+s+w) :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans finSumFinEquiv

theorem clean_config (x y : Word s) :
    config (order s w) a ((x,y),0) = pairBits (s+s+w+a) x y := by
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := (order s w).surjective i
    rw [config,Equiv.symm_apply_apply,Sum.elim_inl,Equiv.symm_apply_apply]
    rcases j with (j|j)|j
    · change Fin s at j
      change bit x j = _
      exact (pair_left (n:=s+s+w+a) (by omega) x y j).symm
    · change Fin s at j
      change bit y j = _
      exact (pair_right (n:=s+s+w+a) (by omega) x y j).symm
    · change Fin w at j
      change bit (0 : Word w) j = _
      rw [bit_zero]
      apply Eq.symm
      exact pair_clean _ _ _ (by change 2*s ≤ s+s+j.val; omega)
  | inr i =>
    rw [config,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (pair_clean _ _ _ (by simp; omega)).symm

theorem listed {U : Sq (Shift s × Word w)} (hu : Alphabet U g a) :
    ∃ gs : List (Gate (s+s+w+a)), gs.length ≤ g ∧
      ∀ x y, diagonal s gs x y = U ((x,y),0) ((x,y),0) := by
  obtain ⟨gs,hg,he⟩ := gate_list_with (order s w) hu
  refine ⟨gs,hg,?_⟩
  intro x y
  let z : Shift s × Word w := ((x,y),0)
  have h := congrArg (fun M => M (config (order s w) a z) z) he
  have hi := (initial_holds (order s w) a).injective
  change run gs (pairBits _ x y) (pairBits _ x y) = _
  rw [←clean_config (a:=a) (w:=w)]
  change (run gs * move (config (order s w) a)) (config (order s w) a z) z =
    (move (config (order s w) a) * U) (config (order s w) a z) z at h
  rw [move_col, Matrix.mul_apply] at h
  simpa only [move,Matrix.of_apply,hi.eq_iff,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,if_true] using h

private theorem entry_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {M : Op A B} {d : ℝ} (h : ‖M‖ ≤ d) (i : B) (j : A) : ‖M i j‖ ≤ d := by
  have hh := (op_norm_iff _ ((norm_nonneg M).trans h)).mpr h (basis j)
  have ha := cauchy (basis i) (M *ᵥ basis j)
  rw [len_basis,one_mul] at ha
  rw [len_basis,mul_one] at hh
  simpa [mul_basis,dotProduct,apply_ite (starRingEnd ℂ),ite_mul] using ha.trans hh


/-- A product phase circuit, including its workspace and all its clean
auxiliary qubits, provides the required input list for tabulation. -/
theorem physical (h : ProductPhaseBound g) (hs : 1 ≤ s) :
    ∃ n : ℕ, 2*s ≤ n ∧ n ≤ (2+2*g)*s ∧ ∃ gs : List (Gate n), gs.length ≤ (2+2*g)*s ∧
      ∀ x y, ‖diagonal s gs x y - χ (x*y)‖ ≤ 1/(2:ℝ)^s := by
  obtain ⟨w,hw,U,hU,hu⟩ := h s hs
  obtain ⟨gs,hg,he⟩ := listed hU
  refine ⟨s+s+w+g*s,by omega,by rw [add_mul,mul_assoc]; omega,gs,
    hg.trans (by rw [add_mul,mul_assoc]; omega),?_⟩
  intro x y
  rw [he]
  have hh := entry_le hu ((x,y),0) (x,y)
  simp only [Matrix.sub_apply,phasePair,Matrix.mul_diagonal,full_phase] at hh
  simpa [init,appendKet,Matrix.mul_apply,Fintype.sum_prod_type,mul_ite] using hh

/-- Cost and accuracy of the classical table computation starting
from the physical lists for a linear-size product phase. Existence of
the lists is distinct from an efficient algorithm to generate them. -/
theorem physical_tables (h : ProductPhaseBound g) (a : ℕ) :
    let C := 2+2*g
    ∃ j K : ℕ, ∀ {p B : ℕ}, 16*divisor (exponent C) ≤ p+1 → B ≤ a*(p+1) →
      let s := subword (exponent C) p
      ∃ n : ℕ, 2*s ≤ n ∧ n ≤ C*s ∧ ∃ gs : List (Gate n), gs.length ≤ C*s ∧
      let X := tabulate s gs j
      totalCost C p gs j ≤ K*2^p ∧
      Exact.Fits X.1 X.2 (32^j * precision C p) ∧
      ∀ x y, ‖Exact.value X.1 X.2 x y - χ (x*y)‖ ≤ 1/(2:ℝ)^(16*B) := by
  intro C
  obtain ⟨j,K,hK⟩ := short_tables C a
  refine ⟨j,K,?_⟩
  intro p B hp hB s
  have hs : 1 ≤ s := Nat.one_le_pow _ _ (by decide)
  obtain ⟨n,hn,hn',gs,hg,he⟩ := physical h hs
  exact ⟨n,hn,hn',gs,hg,hK gs hp hB hn hn' hg he⟩

end UnitaryQFT.Preprocessing.Seed
