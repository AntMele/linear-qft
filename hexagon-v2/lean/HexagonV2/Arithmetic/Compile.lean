import HexagonV2.Arithmetic.Sparse

/-!
# Compiling the arithmetic program

At a composition the two registers representing a sum feed directly
into the next layer. A join takes one more compression stage.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks HexagonV2.Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Matrix J I ℤ} {B C : ℕ}
variable [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {D : Matrix K J ℤ} {F : Matrix K I ℤ} {e p q : ℕ}
open UnitaryQFT.Batch

theorem split_sum (I J A : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Reg A] : Wiring (Equiv.sumArrowEquivProdArrow I J A) := by
  rintro (⟨i,u⟩|⟨j,u⟩)
  · exact ⟨(Sum.inl i,u),fun _ => rfl⟩
  · exact ⟨(Sum.inr j,u),fun _ => rfl⟩

theorem stored.seq (he : stored E s g d) (hd : stored D s h e) :
    stored (D * E) s (g+h) (d+e) := by
  obtain ⟨f,hf,ef⟩ := he
  obtain ⟨r,hr,er⟩ := hd
  refine ⟨_,hf.seq hr,fun x => ?_⟩
  rw [er,ef]
  unfold encode
  rw [mulVec_mulVec]
  exact congrArg (fun M => M *ᵥ readRows x) (Matrix.map_mul (L:=D) (M:=E)
    (f:=Int.castRingHom (Word s))).symm

theorem stored.fork (he : stored E s g d) (hd : stored F s h e) :
    stored (stack E F) s (g+h) (d+e) := by
  obtain ⟨f,hf,ef⟩ := he
  obtain ⟨r,hr,er⟩ := hd
  refine ⟨_,(hf.fork hr).output (split_sum J K (Saved s)).symm,fun x => ?_⟩
  funext j
  cases j with
  | inl j => exact congrFun (ef x) j
  | inr j => exact congrFun (er x) j

theorem stored.join {E : Matrix I J ℤ} {D : Matrix I K ℤ}
    (he : stored E s g d) (hd : stored D s h e)
    (hc : ∀ s, Computes (plus (s:=s)) (s*C) C) :
    stored (stack Eᵀ Dᵀ)ᵀ s (g+h+Fintype.card I*(s*C)) (d+e+C) := by
  obtain ⟨f,hf,ef⟩ := he
  obtain ⟨r,hr,er⟩ := hd
  have ha := ((hf.onFirst (Rows K s)).fork (hr.onSecond (Rows J s))).input
    (split_sum J K (Saved s))
  refine ⟨_,ha.seq (zip_cost hc),fun x => ?_⟩
  funext i
  let y := (fun j => x (Sum.inl j),fun k => x (Sum.inr k))
  change value (plus (f y.1 i,r y.2 i)) = _
  rw [plus_value]
  change readRows (f y.1) i + readRows (r y.2) i = _
  rw [ef,er]
  simp only [encode,mulVec,dotProduct,Fintype.sum_sum_type]
  rfl

omit [DecidableEq I] [DecidableEq J] in
theorem compile (h : Program B E g d)
    (hc : ∀ s, Computes (plus (s:=s)) (s*C) C)
    (h₁ : charge C ((B+1)^2) ≤ a) (h₂ : C ≤ a) :
    ∀ (i : DecidableEq I) (j : DecidableEq J), @stored I J _ _ i j E s (g*s*a) (d*a) := by
  classical
  induction h with
  | @leaf I J _ _ E h =>
    intro i j
    refine (sparse_cost hc h).mono ?_ ?_
    · exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) h₁
    · simpa using h₁
  | seq _ _ he hd =>
    intro i j
    simp only [add_mul]
    exact (he i inferInstance).seq (hd inferInstance j)
  | @fork I J K _ _ _ _ _ _ _ _ _ _ _ he hd =>
    let r : DecidableEq (J ⊕ K) := inferInstance
    intro i j
    have hj := Subsingleton.elim r j
    subst j
    simp only [add_mul]
    exact ((he i inferInstance).fork (hd i inferInstance)).mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  | @join I J K _ _ _ _ _ _ _ _ _ _ _ he hd =>
    let r : DecidableEq (J ⊕ K) := inferInstance
    intro i j
    have hi := Subsingleton.elim r i
    subst i
    simp only [add_mul]
    refine ((he inferInstance j).join (hd inferInstance j) hc).mono (Nat.add_le_add_left ?_ _) (Nat.add_le_add_left ?_ _)
    · rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ h₂
    · simpa using h₂
  | mono _ hg hd he =>
    intro i j
    exact (he i j).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hg)) (Nat.mul_le_mul_right _ hd)

end HexagonV2.Arithmetic
