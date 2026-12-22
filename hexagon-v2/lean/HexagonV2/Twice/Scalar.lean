import HexagonV2.Twice.Second

/-!
# The scalar can be computed one word at a time

For K independent copies, the mean probability is the Kth power of
the mean for one copy. The coefficient of the two-pass circuit is its
square. No simulation of a K-word circuit enters this formula.
-/

noncomputable section
namespace HexagonV2.Twice
open HexagonV2.Checks LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def pack (I A B : Type) : ((I → A) × (I → B)) ≃ (I → A × B) where
  toFun := fun p i => (p.1 i,p.2 i)
  invFun := fun v => (fun i => (v i).1,fun i => (v i).2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def copies (I : Type) [Fintype I] [DecidableEq I] (U : Sq (A × B)) :=
  reorder (pack I A B) (LinearQFT.parallel (fun _ : I => U))

theorem copies_iso {U : Sq (A × B)} (hu : IsIso U) : IsIso (copies I U) :=
  reorder_iso _ (LinearQFT.parallel_iso (fun _ => hu))

theorem weight_product (b : B) (U : Sq (Word s × B)) (x : ListWord I s) :
    weight (fun _ => b) (copies I U) x =
      ∏ i, agree (coordinates (qft s) U) b (x i) (x i) := by
  unfold weight agree
  simp_rw [← amplitudes_coordinate,amplitudes_entry]
  let f (i : I) (a : Word s) := conj (qft s a (x i)) * U (a,b) (x i,b)
  have he : (∑ u, conj (transform I s u x) * copies I U (u,fun _ => b) (x,fun _ => b)) =
      ∏ i, ∑ a, f i a := by
    rw [Fintype.prod_sum f]
    apply sum_congr rfl
    intro u _
    rw [copies,reorder_entry]
    simp only [transform,LinearQFT.parallel,of_apply,map_prod,← prod_mul_distrib]
    rfl
  rw [he,norm_prod,prod_pow]

def meanProb (b : B) (U : Sq (Word s × B)) :=
  avg (fun z => agree (coordinates (qft s) U) b z z)

theorem mean_product (b : B) (U : Sq (Word s × B)) :
    avg (weight (fun _ => b) (copies I U)) = meanProb b U ^ Fintype.card I := by
  let f (_ : I) (z : Word s) := agree (coordinates (qft s) U) b z z
  unfold avg
  simp_rw [weight_product]
  rw [← Fintype.prod_sum f,meanProb,avg,mul_pow]
  simp [f,ListWord,Word,ZMod.card]

theorem batch_scalar {T : Test (ListWord I s) W} (ht : T.sound (transform I s) η)
    (hη : 0 ≤ η) (b : B) {U : Sq (Word s × B)} (hu : IsIso U) :
    ‖zeroBlock (init (Pair I s) (cleanStart T (fun _ : I => b)))
      (raw T (fun _ : I => b) (copies I U)) -
      (↑(meanProb b U ^ (2*Fintype.card I)) : ℂ) • productPhase I s‖ ≤ 3*η := by
  have he := twice_block ht hη (fun _ : I => b) (copies_iso hu)
  rw [mean_product,← pow_mul,mul_comm (Fintype.card I) 2] at he
  exact he

end HexagonV2.Twice
