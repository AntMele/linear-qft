import UnitaryQFT.TCount.Precision
import UnitaryQFT.TCount.Operations

/-! A projective measurement of any Pauli string, with the data retained,
is a free step. This also covers either sign of the measured observable. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {n : ℕ}

private def fourth (z : ℂ) : Prop :=
  z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I

private theorem fourth_mul {x y : ℂ} (hx : fourth x) (hy : fourth y) : fourth (x*y) := by
  rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
    simp [fourth,Complex.I_mul_I]

private theorem axes (j k : Axis) :
    ∃ z, fourth z ∧ sigma j * sigma k = z • sigma (j.1 ^^ k.1,j.2 ^^ k.2) := by
  rcases j with ⟨a,b⟩
  rcases k with ⟨c,d⟩
  refine ⟨(if a && b then Complex.I else 1) * (if c && d then Complex.I else 1) *
    (if b && c then -1 else 1) * (if (a ^^ c) && (b ^^ d) then -Complex.I else 1),?_⟩
  constructor
  · cases a <;> cases b <;> cases c <;> cases d <;> simp [fourth,Complex.I_mul_I]
  ext x y
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp [sigma,Matrix.mul_apply,Complex.I_mul_I]

private theorem product (j k : Fin n → Axis) :
    ∃ l z, fourth z ∧ (words n).op j * (words n).op k = z • (words n).op l := by
  choose z hz he using fun i => axes (j i) (k i)
  refine ⟨fun i => ((j i).1 ^^ (k i).1,(j i).2 ^^ (k i).2),∏ i,z i,?_,?_⟩
  · suffices ∀ s : Finset (Fin n), fourth (∏ i ∈ s, z i) from this _
    intro s
    induction s using Finset.induction_on with
    | empty => simp [fourth]
    | @insert a s ha ih => rw [prod_insert ha]; exact fourth_mul (hz a) ih
  · ext a b
    simp only [prod_word_op,he,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib,word_apply]

/-- The projections for the two outcomes of measuring P. -/
def project (P : Sq (Word n)) (b : Bool) : Sq (Word n) :=
  (2⁻¹:ℂ) • (1 + if b then -P else P)

private theorem test_sum (P Q : Sq (Word n)) (hp : Pᴴ=P) :
    (project P false)ᴴ * Q * project P false + (project P true)ᴴ * Q * project P true =
    (2⁻¹:ℂ) • (Q+P*Q*P) := by
  simp only [project,conjTranspose_smul,Complex.star_def,map_inv₀,map_ofNat,
    conjTranspose_add,conjTranspose_neg,conjTranspose_one,hp,Bool.false_eq_true,
    ↓reduceIte,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,neg_mul,mul_neg,
    one_mul,mul_one]
  ext x y
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul]
  ring

private theorem test_diff (P Q : Sq (Word n)) (hp : Pᴴ=P) :
    (project P false)ᴴ * Q * project P false - (project P true)ᴴ * Q * project P true =
    (2⁻¹:ℂ) • (P*Q+Q*P) := by
  simp only [project,conjTranspose_smul,Complex.star_def,map_inv₀,map_ofNat,
    conjTranspose_add,conjTranspose_neg,conjTranspose_one,hp,Bool.false_eq_true,
    ↓reduceIte,Matrix.smul_mul,Matrix.mul_smul,add_mul,mul_add,neg_mul,mul_neg,
    one_mul,mul_one]
  ext x y
  simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul]
  ring

private theorem project_split (j : Fin n → Axis) :
    (words n).Split (words n) (project ((words n).op j) false) (project ((words n).op j) true) := by
  intro k
  let F := words n
  let P := F.op j
  let Q := F.op k
  rw [test_sum _ _ (F.herm j),test_diff _ _ (F.herm j)]
  have hp : P*P=1 := by simpa only [F.herm] using F.iso j
  have two (M : Sq (Word n)) : (2⁻¹:ℂ) • (M+M) = M := by
    ext x y; simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]; ring
  obtain ⟨l,z,hz,h⟩ := product j k
  have hh : Q*P = conj z • F.op l := by
    have e := congrArg Matrix.conjTranspose h
    simpa only [conjTranspose_mul,conjTranspose_smul,(words n).herm,Complex.star_def] using e
  have hcase : (P*Q = Q*P ∧ F.Signed (P*Q)) ∨ P*Q = -(Q*P) := by
    change P*Q = z • F.op l at h
    rcases hz with rfl|rfl|rfl|rfl
    · left; rw [h,hh]; simp; exact Or.inr ⟨l,Or.inl rfl⟩
    · left; rw [h,hh]; simp; exact Or.inr ⟨l,Or.inr rfl⟩
    · right; rw [h,hh]; simp
    · right; rw [h,hh]; simp
  rcases hcase with ⟨e,hs⟩|e
  · have he : P*Q*P = Q := by rw [e,mul_assoc,hp,mul_one]
    rw [he,two,← e,two]
    exact ⟨.inr ⟨k,.inl rfl⟩,hs⟩
  · have he : P*Q*P = -Q := by rw [e,neg_mul,mul_assoc,hp,mul_one]
    rw [he,e,add_neg_cancel,neg_add_cancel,smul_zero]
    exact ⟨.inl rfl,.inl rfl⟩

theorem pauli_measure (j : Fin n → Axis) (b : Bool) :
    Run (words n) (words n) 0 (project ((words n).op j) b) := by
  have h := project_split j
  cases b
  · exact .free h
  · apply Run.free (N:=project ((words n).op j) false)
    intro k
    rw [add_comm,← neg_sub]
    refine ⟨(h k).1,?_⟩
    rcases (h k).2 with e|⟨l,e|e⟩
    · left; rw [e,neg_zero]
    · right; exact ⟨l,.inr (congrArg Neg.neg e)⟩
    · right; exact ⟨l,.inl (by rw [e,neg_neg])⟩

end UnitaryQFT.TCount
