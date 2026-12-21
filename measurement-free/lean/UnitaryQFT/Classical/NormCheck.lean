import UnitaryQFT.Classical.NormTest
import UnitaryQFT.Classical.Scalar

/-! An executable operator-norm test for matrices in the tower of real
quadratic extensions, with no numerical comparison of complex numbers. -/
namespace UnitaryQFT.Preprocessing
open Matrix LinearQFT

variable {A B : Type} {n : ℕ}

namespace ExactGram

def sum (f : A → Scalar n) : List A → Scalar n
  | [] => Scalar.rat 0
  | i::is => Scalar.add (f i) (sum f is)

def gram (bs : List B) (M : B → A → Scalar n) (i j : A) :=
  sum (fun k => Scalar.mul (Scalar.conj (M k i)) (M k j)) bs

def square (as : List A) (bs : List B) (M : B → A → Scalar n) :
    ℕ → A → A → Scalar n
  | 0 => gram bs M
  | t+1 => gram as (square as bs M t)

theorem val_sum [DecidableEq A] (f : A → Scalar n)
    (as : List A) (ha : as.Nodup) :
    (sum f as).val = ∑ i ∈ as.toFinset, (f i).val := by
  induction as with
  | nil => simp [sum,Scalar.val_rat]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp ha
    rw [sum,Scalar.val_add,ih hl,List.toFinset_cons,Finset.sum_insert (by simpa using hi)]

theorem full [DecidableEq A] [Fintype A] {as : List A} (ha : ∀ i, i ∈ as) :
    as.toFinset = Finset.univ := by
  ext i
  simp [ha]

theorem val_gram [Fintype B] {bs : List B}
    (hb : bs.Nodup) (hb' : ∀ j, j ∈ bs) (M : B → A → Scalar n) (i j : A) :
    (gram bs M i j).val = ∑ k, star (M k i).val * (M k j).val := by
  classical
  rw [gram,val_sum _ _ hb,full hb']
  simp only [Scalar.val_mul, Scalar.val_conj,Complex.star_def]

theorem val_square [Fintype A] [Fintype B] {as : List A} {bs : List B}
    (ha : as.Nodup) (ha' : ∀ i, i ∈ as) (hb : bs.Nodup) (hb' : ∀ j, j ∈ bs)
    (M : B → A → Scalar n) (t : ℕ) (i j : A) :
    (square as bs M t i j).val =
      gramPow (Matrix.of fun k l => (M k l).val) t i j := by
  induction t generalizing i j with
  | zero =>
    simp only [square,val_gram hb hb',gramPow,Matrix.mul_apply,conjTranspose_apply,of_apply]
  | succ t ih =>
    simp only [square,val_gram ha ha',gramPow,Matrix.mul_apply,conjTranspose_apply,ih]

theorem length_eq [Fintype A] {as : List A} (ha : as.Nodup) (ha' : ∀ i, i ∈ as) :
    as.length = Fintype.card A := by
  classical
  rw [← List.toFinset_card_of_nodup ha,full ha',Finset.card_univ]

end ExactGram

def testAt (as : List A) (bs : List B) (M : B → A → Scalar n) (t : ℕ) (δ : ℚ) : Bool :=
  let H := ExactGram.square as bs M t
  let bound := δ^(2^(t+1) : ℕ)
  as.all fun i => as.all fun j => Scalar.within (H i j) bound

def test (as : List A) (bs : List B) (M : B → A → Scalar n) (δ : ℚ) : Bool :=
  testAt as bs M (testDepth as.length) δ

variable [Fintype A] [Fintype B] {as : List A} {bs : List B}

theorem testAt_iff (ha : as.Nodup) (ha' : ∀ i, i ∈ as) (hb : bs.Nodup)
    (hb' : ∀ j, j ∈ bs) (M : B → A → Scalar n) (t : ℕ) (δ : ℚ) :
    testAt as bs M t δ = true ↔ normTestAt (Matrix.of fun i j => (M i j).val) t (δ:ℝ) := by
  simp only [testAt,List.all_eq_true,ha',forall_const,Scalar.within_iff,
    ExactGram.val_square ha ha' hb hb',Rat.cast_pow,normTestAt]

theorem test_iff (ha : as.Nodup) (ha' : ∀ i, i ∈ as) (hb : bs.Nodup)
    (hb' : ∀ j, j ∈ bs) (M : B → A → Scalar n) (δ : ℚ) :
    test as bs M δ = true ↔ normTest (Matrix.of fun i j => (M i j).val) (δ:ℝ) := by
  rw [test,ExactGram.length_eq ha ha']
  exact testAt_iff ha ha' hb hb' _ _ _

end UnitaryQFT.Preprocessing
