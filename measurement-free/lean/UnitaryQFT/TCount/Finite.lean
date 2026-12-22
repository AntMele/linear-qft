import UnitaryQFT.TCount.Padding
import UnitaryQFT.TCount.Average

/-! The finite-size term is needed when both n and log(1/ε) are bounded,
since the two asymptotic estimates have additive constants. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ} {ι : Type} {ε C : ℝ}

theorem clipped {w v : Ket (Word n)}
    (hw : ∑ j, max 0 (|(words n).r w j|-120) = (Fintype.card (Word n):ℝ)*29)
    (hv : (words n).Stable v) : hits w v ≤ 149 * len v ^2 := by
  classical
  let F := words n
  let N := (Fintype.card (Word n):ℝ)
  let L := F.supp v
  let e (j) := max 0 (|F.r w j|-120)
  have hc : (L.card:ℝ) ≤ N := by unfold L N; exact_mod_cast F.stable_card hv
  have he : N * hits w v = ∑ j ∈ L, F.r w j * F.r v j := by
    unfold N hits; rw [← F.overlap]
    symm; apply sum_subset (subset_univ _)
    intro j _ hj
    have hh : F.r v j = 0 := by simpa [L] using hj
    rw [hh,mul_zero]
  have hs : ∑ j ∈ L, e j ≤ N*29 := by
    change _ ≤ (Fintype.card (Word n):ℝ)*29
    rw [← hw]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_left _ _)
  apply le_of_mul_le_mul_left _ (show 0<N by unfold N; positivity)
  rw [he]
  calc
    _ ≤ ∑ j ∈ L, (120+e j) * len v ^2 := by
      apply sum_le_sum; intro j _
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul ?_ (F.bound _ _) (abs_nonneg _) ?_
      · linarith [show |F.r w j|-120 ≤ e j from le_max_right _ _]
      · have : 0 ≤ e j := le_max_left _ _; linarith
    _ ≤ (N*120+N*29) * len v ^2 := by
      rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith
    _ = _ := by ring

/-- A pure input contributes at most the sum of the unweighted basis
probabilities on the same measurement history. -/
theorem mass_domination {v : Ket (Word n)} (hv : len v = 1) (U : Sq (Word n)) :
    len (U *ᵥ v)^2 ≤ ∑ x, len (U *ᵥ basis x)^2 := by
  simp only [len_sq,mul_basis]
  rw [sum_comm]
  apply sum_le_sum; intro y _
  have he : len (star (U y)) ^2 = ∑ x, ‖U y x‖^2 := by simp [len_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _) (cauchy (star (U y)) v) 2
  rw [star_star,hv,mul_one,he] at h
  exact h

namespace Protocol

/-- Only histories on which a T gate was used contribute to δ. -/
def paid (P : Protocol n ι) (v : Ket (Word n)) (i : ι) : ℝ :=
  if P.t i = 0 then 0 else len (P.K i *ᵥ v)^2

/-- Even for error approaching one there is a stabilizer input on
which the probability of using at least one T gate exceeds 1/624. -/
theorem forced (P : Protocol n ι) (hn : 4 ≤ n) (he : ε < 1)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) :
    ∃ v : Ket (Word n), (words n).Stable v ∧ len v = 1 ∧
      ∃ δ : ℝ, HasSum (P.paid v) δ ∧ 1/624 < δ := by
  obtain ⟨v,w,hv,hl,hw,hi,hx⟩ := witness hn
  obtain ⟨b,hb,hb'⟩ := P.tests hd hl w (by nlinarith [len_nonneg w])
  rw [hw] at hb'
  have hsum : Summable (P.paid v) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (P.mass hl).summable
    · intro i; unfold paid; split <;> positivity
    · intro i; unfold paid; split <;> first | exact sq_nonneg _ | exact le_rfl
  obtain ⟨δ,hδ⟩ := hsum
  refine ⟨v,hv,hl,δ,hδ,?_⟩
  have h := hasSum_le (hf:=hb)
    (hg:=((P.mass hl).mul_left 149).add (hδ.mul_left 312)) (fun i => by
      by_cases ht : P.t i = 0
      · have hu := (P.history i).prepare hv
        rw [ht] at hu
        simpa [paid,ht] using clipped hx hu.zero
      · have hg := pow_le_pow_left₀ (norm_nonneg _) (cauchy w (P.K i *ᵥ v)) 2
        rw [mul_pow,hw] at hg
        rw [paid,if_neg ht,hits]
        linarith only [hg,sq_nonneg (len (P.K i *ᵥ v))])
  linarith

/-- Transfer the probability on the witness input to the average
over all computational-basis inputs. -/
theorem finite_bound (P : Protocol n ι) (hn : 4 ≤ n) (he : ε < 1)
    (hd : Process.diamond P.channel (fourierChannel n) ≤ ε) (hc : P.ExpectedLE C) :
    1 ≤ 624*(Fintype.card (Word n):ℝ)*C := by
  obtain ⟨v,_,hl,δ,hδ,hd'⟩ := P.forced hn he hd
  obtain ⟨f,hf,_,ha⟩ := P.means hc
  have hs := hasSum_sum (s:=univ) (fun x _ => hf x)
  have h := hasSum_le (hf:=hδ) (hg:=hs) (fun i => by
    unfold paid
    split
    · exact sum_nonneg fun x _ => P.cost_nn x i
    · rename_i ht
      apply (mass_domination hl _).trans
      apply sum_le_sum; intro x _
      exact le_mul_of_one_le_left (sq_nonneg _)
        (by exact_mod_cast (show 1 ≤ P.t i by omega)))
  linarith

end Protocol
end UnitaryQFT.TCount
