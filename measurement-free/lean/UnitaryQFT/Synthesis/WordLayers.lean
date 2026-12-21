import UnitaryQFT.Synthesis.Reorder
import UnitaryQFT.Shifts.Retained

/-! Factor the two scans into simultaneous transforms and one product
diagonal each. Only the choice of the control words changes. -/
noncomputable section
namespace UnitaryQFT.WordLayers
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts
open scoped Matrix.Norms.L2Operator

abbrev W (q k : ℕ) := Fin (k+1) → Word q
def transforms (q k : ℕ) : Sq (W q k) := parallel (fun _ => qft q)

def odd (q k : ℕ) : Pairs q k ≃ W q k × W q k where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i,x.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

def even (q k : ℕ) := (odd q k).trans (Equiv.prodComm _ _)

theorem odd_wire (q k : ℕ) : Wiring (odd q k) := by
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ⟨(i,Sum.inl j),fun _ => rfl⟩
  · exact ⟨(i,Sum.inr j),fun _ => rfl⟩

theorem even_wire (q k : ℕ) : Wiring (even q k) :=
  (odd_wire q k).trans (Wiring.comm _ _)

variable {q k : ℕ}

def nextWord (x : W q k) : W q k :=
  fun i => if h : i.val+1 < k+1 then x ⟨i.val+1,h⟩ else 0

theorem next_proj : Projection (nextWord (q:=q) (k:=k)) := by
  rintro ⟨i,j⟩
  by_cases h : i.val+1 < k+1
  · exact Or.inr ⟨(⟨i.val+1,h⟩,j),fun x => by rw [at_array,nextWord,dif_pos h]; rfl⟩
  · exact Or.inl ⟨atBit (0 : Word q) j,fun x => by rw [at_array,nextWord,dif_neg h]⟩

def phases (f : W q k → W q k) : Sq (W q k × W q k) :=
  diagonal (fun x => ∏ i, turn (((x.1 i).val:ℝ) * high (f x.2 i) / (2^q * 2^(q/2))))

def layer (f : W q k → W q k) : Sq (W q k × W q k) :=
  (onLeft (transforms q k) (W q k))ᴴ * phases f * onLeft (transforms q k) (W q k)

theorem layer_apply (f : W q k → W q k) (y x : W q k × W q k) :
    layer f y x = if y.2 = x.2 then
      ∏ i, wordCoupling q (high (f x.2 i)) (y.1 i) (x.1 i) else 0 := by
  let D (i : Fin (k+1)) := diagonal
    (fun h : Word q => turn ((h.val:ℝ) * high (f x.2 i) / (2^q * 2^(q/2))))
  have e : (transforms q k)ᴴ * parallel D * transforms q k =
      parallel (fun i => wordCoupling q (high (f x.2 i))) := by
    rw [transforms, parallel_adjoint, parallel_mul, parallel_mul]
    rfl
  have ed : parallel D = diagonal (fun z : W q k => ∏ i,
      turn (((z i).val:ℝ) * high (f x.2 i) / (2^q * 2^(q/2)))) := by
    ext z w
    by_cases h : z = w
    · simp [parallel,D,h]
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      rw [diagonal_apply_ne _ h]
      exact prod_eq_zero (mem_univ i) (by simp [D,hi])
  rw [ed] at e
  have e' := congrArg (fun M => M y.1 x.1) e
  dsimp only at e'
  rw [Matrix.mul_apply] at e'
  simp only [Matrix.mul_diagonal,conjTranspose_apply,parallel,of_apply] at e'
  obtain ⟨y₁,y₂⟩ := y
  obtain ⟨x₁,x₂⟩ := x
  dsimp only at e' ⊢
  rw [layer, phases, Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : y₂ = x₂
  · simp only [h, if_true, Matrix.mul_diagonal,conjTranspose_apply,onLeft_apply,
      mul_ite, mul_zero, Fintype.sum_ite_eq']
    exact e'
  · simp [h, Ne.symm h, Matrix.mul_diagonal,conjTranspose_apply,onLeft_apply, mul_ite]

theorem odd_eq (q k : ℕ) : scanPairs (oddLocal q k false) (k+1) =
    (layer id).submatrix (odd q k) (odd q k) := by
  ext y x
  rw [unique_path _ (odd_forward _ _ _), submatrix_apply,layer_apply]
  by_cases h : (odd q k y).2 = (odd q k x).2
  · rw [if_pos h]
    exact prod_congr rfl fun i _ => if_pos ⟨congrFun h i,Or.inl rfl⟩
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg (fun hz => hi hz.1))

theorem even_eq (q k : ℕ) : scanPairs (evenLocal q k) (k+1) =
    (layer nextWord).submatrix (even q k) (even q k) := by
  ext y x
  rw [unique_path _ (even_forward _ _), submatrix_apply,layer_apply]
  by_cases h : (even q k y).2 = (even q k x).2
  · rw [if_pos h]
    refine prod_congr rfl fun i _ => ?_
    have hi : (y i).1 = (x i).1 := congrFun h i
    rw [evenLocal, if_pos hi, evenGate_control]
    have he : control x i = high (nextWord (even q k x).2 i) := by
      unfold control nextWord
      split <;> simp [even,odd,high]
    rw [he]
    rfl
  · rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem final_eq (q k : ℕ) : finalWords q k =
    (onRight (W q k) (transforms q k) * onLeft (transforms q k) (W q k)).submatrix
      (odd q k) (odd q k) := by
  ext y x
  simp [finalWords, submatrix_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    onLeft_apply, onRight_apply, mul_ite, transforms, parallel, odd, prod_mul_distrib,mul_comm]

end UnitaryQFT.WordLayers
