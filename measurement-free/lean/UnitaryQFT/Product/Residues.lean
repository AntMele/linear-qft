import UnitaryQFT.Product.Criterion

/-! Fair bits for independent uniform residues. Each cyclic word has
one unused bit string. Keeping this normalization in the scalar avoids
paying the rejection probability as an approximation error. -/
noncomputable section
namespace UnitaryQFT.Product
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts

variable {M p r : ℕ} [NeZero M] {J : Type} [Fintype J] [DecidableEq J]

def pack (e : Word r ≃ (J → Word p)) (w : Grid M J) : Word r :=
  e.symm (fun i => (w i).val)

omit [Fintype J] [DecidableEq J] in
theorem pack_injective (e : Word r ≃ (J → Word p)) (hp : M ≤ 2^p) :
    Function.Injective (pack (M := M) e) := by
  intro u v h
  have hw := e.symm.injective h
  funext i
  have he := congrArg ZMod.val (congrFun hw i)
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ((u i).val_lt.trans_le hp),
    Nat.mod_eq_of_lt ((v i).val_lt.trans_le hp)] at he
  exact ZMod.val_injective M he

def residues (M : ℕ) [NeZero M] (e : Word r ≃ (J → Word p)) :=
  Function.partialInv (pack (M := M) e)

theorem residues_sum (e : Word r ≃ (J → Word p)) (hp : M ≤ 2^p)
    (F : Grid M J → ℂ) : (∑ i, (residues M e i).elim 0 F) = ∑ w, F w := by
  have hinj := pack_injective e hp
  let f := pack (M := M) e
  have h : ∀ i ∈ univ, i ∉ univ.image f → (residues M e i).elim 0 F = 0 := by
    intro i _ hi
    cases he : residues M e i with
    | none => rfl
    | some w =>
      exact (hi (mem_image.mpr ⟨w,mem_univ _,(Function.partialInv_of_injective hinj _ _).mp he⟩)).elim
  rw [← sum_subset (subset_univ (univ.image f)) h, sum_image hinj.injOn]
  simp [residues,Function.partialInv_left hinj]

private theorem deleted (M j : ℕ) :
    (M+1)*(M+1)^j ≤ (M+1)*M^j + j*(M+1)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := Nat.mul_le_mul_right (M+1) ih
    have hu := Nat.mul_le_mul_left (M+1) (Nat.pow_le_pow_left (Nat.le_succ M) j)
    simp only [pow_succ]
    nlinarith only [hh,hu]

theorem residues_mass (hp : M+1 = 2^p) (hj : 4*Fintype.card J ≤ 2^p)
    (hr : r = p * Fintype.card J) : 3*2^r ≤ 4*Fintype.card (Grid M J) := by
  rw [hr,pow_mul,← hp]
  rw [← hp] at hj
  simp only [Grid,Fintype.card_fun,ZMod.card]
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos M)
  have he := Nat.mul_le_mul_right ((M+1)^Fintype.card J) hj
  nlinarith only [he,deleted M (Fintype.card J)]

end UnitaryQFT.Product
