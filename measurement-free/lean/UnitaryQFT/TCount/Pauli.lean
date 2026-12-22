import UnitaryQFT.Precision.Scaled

/-! Hermitian Pauli coordinates, with unnormalized state vectors throughout. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

variable {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [Fintype K]

def ev (P : Sq A) (v : Ket A) : ℂ := star v ⬝ᵥ (P *ᵥ v)

theorem ev_sum (P : Sq A) (v : Ket A) :
    ev P v = ∑ x, ∑ y, conj (v x) * P x y * v y := by
  simp [ev,mulVec,dotProduct,mul_sum,mul_assoc]

theorem ev_real {P : Sq A} (h : Pᴴ = P) (v : Ket A) :
    ((ev P v).re : ℂ) = ev P v := by
  have he : conj (ev P v) = ev P v := by
    change star (star v ⬝ᵥ (P *ᵥ v)) = _
    rw [← star_dotProduct, star_mulVec,h,← dotProduct_mulVec]; rfl
  exact Complex.conj_eq_iff_re.mp he

@[simp] theorem ev_one [DecidableEq A] (v : Ket A) : ev 1 v = (len v : ℂ)^2 := by
  rw [ev,one_mulVec,len_sq_complex]

theorem ev_pull (M : Op A B) (P : Sq B) (v : Ket A) :
    ev P (M *ᵥ v) = ev (Mᴴ * P * M) v := by
  simp only [ev,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,Matrix.mul_assoc]

theorem ev_add (P Q : Sq A) (v : Ket A) :
    ev (P+Q) v = ev P v + ev Q v := by simp [ev, add_mulVec, dotProduct_add]
theorem ev_smul (c : ℂ) (P : Sq A) (v : Ket A) :
    ev (c • P) v = c * ev P v := by simp [ev, smul_mulVec, dotProduct_smul]
theorem ev_scale (c : ℂ) (P : Sq A) (v : Ket A) :
    ev P (c • v) = (‖c‖:ℂ)^2 * ev P v := by
  rw [ev,star_smul,mulVec_smul,smul_dotProduct,dotProduct_smul,← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
  simp [ev,mul_assoc]

/-- The properties of the Pauli basis used in the proof. -/
structure Frame (A J : Type) [Fintype A] [DecidableEq A] [Fintype J] where
  op : J → Sq A
  ident : J
  one : op ident = 1
  herm : ∀ j, (op j)ᴴ = op j
  iso : ∀ j, (op j)ᴴ * op j = 1
  dual : ∀ a b c d, (∑ j, op j a b * op j c d) =
    if a = d ∧ b = c then (Fintype.card A : ℂ) else 0

variable [DecidableEq A] [DecidableEq B]

namespace Frame
variable (F : Frame A J) (G : Frame B K)

def pair : Frame (A × B) (J × K) where
  op j := Matrix.of fun x y => F.op j.1 x.1 y.1 * G.op j.2 x.2 y.2
  ident := (F.ident,G.ident)
  one := by
    ext ⟨x,a⟩ ⟨y,b⟩
    simp [F.one,G.one,one_apply,ite_and]; grind
  herm := by
    rintro ⟨i,j⟩
    ext ⟨x,a⟩ ⟨y,b⟩
    simp only [conjTranspose_apply,of_apply,star_mul']
    rw [← conjTranspose_apply,← conjTranspose_apply,F.herm,G.herm]
  iso := by
    rintro ⟨i,j⟩
    ext ⟨x,a⟩ ⟨y,b⟩
    have h : (F.op i)ᴴ * F.op i = 1 := F.iso i
    have g : (G.op j)ᴴ * G.op j = 1 := G.iso j
    calc
      _ = ((F.op i)ᴴ * F.op i) x y * ((G.op j)ᴴ * G.op j) a b := by
        simp only [Matrix.mul_apply,conjTranspose_apply,of_apply,Fintype.sum_prod_type,
          star_mul',sum_mul]
        simp only [mul_sum]
        apply sum_congr rfl; intro u _
        apply sum_congr rfl; intro w _; ring
      _ = _ := by simp [h,g,one_apply,ite_and]; grind
  dual := by
    rintro ⟨x,a⟩ ⟨y,b⟩ ⟨z,c⟩ ⟨w,d⟩
    calc
      _ = (∑ i, F.op i x y * F.op i z w) * (∑ j, G.op j a b * G.op j c d) := by
        rw [Fintype.sum_prod_type,sum_mul]
        apply sum_congr rfl; intro i _; rw [mul_sum]
        apply sum_congr rfl; intro j _; simp only [of_apply]; ring
      _ = _ := by
        simp only [F.dual,G.dual,Prod.mk.injEq,Fintype.card_prod,Nat.cast_mul]
        split_ifs <;> simp <;> grind

@[simp] theorem pair_apply (i : J) (j : K) (x y : A) (a b : B) :
    (F.pair G).op (i,j) (x,a) (y,b) = F.op i x y * G.op j a b := rfl

def r (v : Ket A) (j : J) : ℝ := (ev (F.op j) v).re

theorem cr (v : Ket A) (j : J) : (F.r v j : ℂ) = ev (F.op j) v := ev_real (F.herm j) v

@[simp] theorem identity (v : Ket A) : F.r v F.ident = len v ^2 := by
  simp [r,F.one,← Complex.ofReal_pow]

theorem bound (v : Ket A) (j : J) : |F.r v j| ≤ len v ^ 2 := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,F.cr]
  simpa [isIso_gram _ (F.iso j) v,pow_two] using cauchy v (F.op j *ᵥ v)

end Frame

namespace Frame
variable (F : Frame A J)

theorem reconstruct (v : Ket A) (a b : A) :
    ∑ j, ev (F.op j) v * F.op j a b = Fintype.card A * (conj (v b) * v a) := by
  simp only [ev_sum,sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ x, ∑ y, conj (v x) * v y * (∑ j, F.op j x y * F.op j a b) := by
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      rw [mul_sum]
      apply sum_congr rfl; intro j _; ring
    _ = _ := by
      simp only [F.dual,ite_and]
      simp_rw [mul_ite, mul_zero]
      simp; ring

theorem overlap (v w : Ket A) :
    ∑ j, F.r v j * F.r w j = (Fintype.card A : ℝ) * ‖star v ⬝ᵥ w‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast,F.cr]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def,← star_dotProduct]
  simp only [ev_sum _ w, mul_sum, dotProduct,Pi.star_apply,Complex.star_def]
  rw [sum_comm]
  calc
    _ = ∑ x, ∑ y, conj (w x) * (∑ j, ev (F.op j) v * F.op j x y) * w y := by
      apply sum_congr rfl; intro x _
      rw [sum_comm]
      apply sum_congr rfl; intro y _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl; intro j _; ring
    _ = _ := by
      simp only [F.reconstruct]
      rw [sum_comm]
      apply sum_congr rfl; intro x _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl; intro y _; ring

theorem parseval (v : Ket A) :
    ∑ j, F.r v j ^ 2 = (Fintype.card A : ℝ) * (len v ^ 2)^2 := by
  simpa only [← sq,← len_sq_complex,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] using F.overlap v v

def Stable (v : Ket A) : Prop :=
  ∀ j, F.r v j = 0 ∨ F.r v j = len v ^2 ∨ F.r v j = -(len v ^2)

open Classical in
def supp (v : Ket A) : Finset J := univ.filter fun j => F.r v j ≠ 0

@[simp] theorem mem_supp (v : Ket A) (j : J) : j ∈ F.supp v ↔ F.r v j ≠ 0 := by
  classical
  simp [supp]

theorem stable_card {v : Ket A} (h : F.Stable v) :
    (F.supp v).card ≤ Fintype.card A := by
  classical
  by_cases hv : len v = 0
  · have hs : F.supp v = ∅ := by
      ext j; have := F.bound v j; simp [hv] at this; simp [this]
    simp [hs]
  have hsum : ((F.supp v).card:ℝ) * (len v ^2)^2 = (Fintype.card A:ℝ)*(len v ^2)^2 := by
    calc
      _ = ∑ _j ∈ F.supp v, (len v ^2)^2 := by simp
      _ = ∑ j ∈ F.supp v, F.r v j ^2 := by
        apply sum_congr rfl
        intro j hj
        rcases (h j).resolve_left ((F.mem_supp v j).mp hj) with he|he
        · rw [he]
        · rw [he,neg_sq]
      _ = ∑ j, F.r v j ^2 := by
        apply sum_subset (subset_univ _)
        intro j _ hj; simp at hj; simp [hj]
      _ = _ := F.parseval _
  have := le_of_mul_le_mul_right hsum.le (by positivity)
  exact_mod_cast this

end Frame
