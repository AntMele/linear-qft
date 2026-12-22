import HexagonV2.Erase.Hits
import HexagonV2.Twice.Magnitude

/-!
# Computing the average read probability

The read may succeed even with nonzero work, so we sum over those
outputs. Keeping just the clean one gives a convenient lower bound.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


theorem answer_entry (U : Sq (ListWord I s × B)) (b c : B) (x : ListWord I s) :
    answers U b (x,c) x = conj (amplitudes (transform I s) b U x (x,c)) := by
  have he : answers U b = (amplitudes (transform I s) b U)ᴴ := by
    rw [amplitudes,conjTranspose_mul,conjTranspose_conjTranspose]; rfl
  rw [he,conjTranspose_apply,Complex.star_def]

theorem hit_lower (U : Sq (ListWord I s × B)) (b : B) (x : ListWord I s) :
    weight b U x ≤ hit U b x := by
  have h := single_le_sum (f:=fun c => ‖answers U b (x,c) x‖^2)
    (fun c _ => sq_nonneg _) (mem_univ b)
  dsimp only at h
  rw [answer_entry,RCLike.norm_conj,amplitudes_coordinate] at h
  exact h

theorem hit_mem {U : Sq (ListWord I s × B)} (hu : IsIso U) (b : B) (x : ListWord I s) :
    hit U b x ∈ Set.Icc (0:ℝ) 1 := by
  have he := (answers_iso hu b) (basis x)
  rw [len_basis,mul_basis] at he
  have hh := congrArg (fun r : ℝ => r^2) he
  dsimp only at hh
  rw [len_sq,Fintype.sum_prod_type,one_pow] at hh
  refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  rw [← hh]
  exact single_le_sum (f:=fun y => ∑ c, ‖answers U b (y,c) x‖^2)
    (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _)) (mem_univ x)

def singleHit (b : B) (U : Sq (Word s × B)) (z : Word s) :=
  ∑ c, ‖amplitudes (qft s) b U z (z,c)‖^2

theorem hit_product (U : Sq (Word s × B)) (b : B) (x : ListWord I s) :
    hit (copies I U) (fun _ => b) x = ∏ i, singleHit b U (x i) := by
  have he (c : I → B) :
      amplitudes (transform I s) (fun _ => b) (copies I U) x (x,c) =
        ∏ i, amplitudes (qft s) b U (x i) (x i,c i) := by
    simp_rw [amplitudes_entry]
    rw [Fintype.prod_sum (fun (i : I) (y : Word s) => conj (qft s y (x i)) * U (y,b) (x i,c i))]
    apply sum_congr rfl
    intro u _
    rw [copies,reorder_entry]
    simp only [transform,LinearQFT.parallel,of_apply,map_prod,← prod_mul_distrib]
    rfl
  simp only [hit,answer_entry,RCLike.norm_conj,he,norm_prod,← prod_pow,singleHit]
  exact (Fintype.prod_sum (fun (i : I) (c : B) =>
    ‖amplitudes (qft s) b U (x i) (x i,c)‖^2)).symm

theorem average_hit (U : Sq (Word s × B)) (b : B) :
    avg (hit (copies I U) (fun _ => b)) = avg (singleHit b U) ^ Fintype.card I := by
  unfold avg
  simp_rw [hit_product]
  rw [← Fintype.prod_sum (fun (_ : I) => singleHit b U),mul_pow]
  simp [ListWord,Word,ZMod.card]

theorem average_hit_mem {U : Sq (Word s × B)} {b : B} (hu : IsIso U)
    (hd : Near (U * init _ b) (init _ b * qft s) η) (hm : 8*(Fintype.card I:ℝ)*η ≤ 1) :
    avg (hit (copies I U) (fun _ => b)) ∈ Set.Icc (1/2:ℝ) 1 := by
  obtain ⟨ha,hb⟩ := mean_bounds hu hd
  have hn : 0 ≤ η := by linarith [ha.2]
  have he : meanProb b U ^ Fintype.card I ∈ Set.Icc (1/2:ℝ) 1 :=
    power_lower ha hb (by nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])
  rw [← mean_product] at he
  exact ⟨he.1.trans (avg_mono (hit_lower _ _)),
    (avg_mem (hit_mem (copies_iso hu) (fun _ : I => b))).2⟩

end HexagonV2.Erase
