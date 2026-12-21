import UnitaryQFT.Product.PortCover

/-! One binary table suffices on both sides of all the matchings. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M p b T g : ℕ} [NeZero M] [NeZero p] {I C : Type} [Fintype I] [Fintype C]

def group (b : ℕ) (i : Fin 5) : Finset (Ports b) :=
  univ.image (fun j => ⟨i,j⟩)

theorem group_inj (i : Fin 5) :
    Function.Injective (fun j : Fin (degree b i) => (⟨i,j⟩ : Ports b)) := by
  intro u v h
  simpa using h

@[simp] theorem group_card (i : Fin 5) : (group b i).card = degree b i := by
  rw [group,card_image_of_injective _ (group_inj _),card_univ,Fintype.card_fin]

def trans (P C : Type) : (P → C → Bool) ≃ (C → P → Bool) where
  toFun x c i := x i c
  invFun x i c := x c i
  left_inv _ := rfl
  right_inv _ := rfl

def bound (C : Type) [Fintype C] (b T : ℕ) : ℝ :=
  5*((volume C (Fintype.card C):ℝ)*(15/16)^b) +
    (volume (Ports b) T:ℝ)*(15/16)^Fintype.card C

theorem exists_table (M : ℕ) [NeZero M] (hb : 0 < b) (h : bound C b T < 1) :
    ∃ A : Ports b → C → Bool,
      (∀ i, good (H := 128) M 96 (Fintype.card C) (group b i) A) ∧
        good (H := 8192) M 1024 T univ (trans _ _ A) := by
  have hh (i : Fin 5) := cover_cost (C := C) (M := M) (H := 128) (K := 96)
    (Fintype.card C) (group b i) (by decide) (by decide)
  choose f hf he hp using hh
  obtain ⟨r,hr,hu,hq⟩ := cover_cost (C := Ports b) (M := M) (H := 8192) (K := 1024)
    T (univ : Finset C) (by decide) (by decide)
  let N := (Fintype.card (Ports b → C → Bool) : ℝ)
  let q := fun A => (∑ i, f i A) + r (trans _ _ A)
  have heq : ∑ A, q A ≤ bound C b T * N := by
    unfold q bound
    rw [sum_add_distrib,sum_comm,Equiv.sum_comp,add_mul]
    apply add_le_add
    · have h' (i : Fin 5) : (∑ A, f i A) ≤
          (volume C (Fintype.card C):ℝ)*(15/16)^b*N := by
        apply (he i).trans
        have hd : b ≤ degree b i := by
          refine Fin.cases ?_ (fun _ => ?_) i
          · simp only [degree,Fin.cases_zero]
            nlinarith
          · simp [degree]
        rw [group_card]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hd) (by positivity))
          (Nat.cast_nonneg _)
      apply (sum_le_sum (s := univ) (fun i _ => h' i)).trans
      simp [mul_assoc]
    · rw [card_univ,← Fintype.card_congr (trans (Ports b) C)] at hu
      exact hu
  have he' : ∃ A, q A < 1 := by
    by_contra! h'
    have hq' := sum_le_sum (s := univ) (fun A _ => h' A)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hq'
    exact (mul_lt_of_lt_one_left (by unfold N; positivity : 0 < N) h).not_ge (hq'.trans heq)
  obtain ⟨A,hA⟩ := he'
  have hn := sum_nonneg (s := univ) (fun i _ => hf i A)
  have hnr := hr (trans _ _ A)
  unfold q at hA
  refine ⟨A,fun i => hp i A ?_,hq _ (by linarith)⟩
  have hl := single_le_sum (s := univ) (f := fun i => f i A) (fun i _ => hf i A) (mem_univ i)
  linarith

def assign (G : Net p b I C) (A : Ports b → C → Bool) : Net p b I C where
  src := G.src
  shift := G.shift
  alpha e _ := univ.filter (fun c => A e c)
  beta e _ := univ.filter (fun c => A e c)

omit [NeZero p] [Fintype I] in
theorem sends (G : Net p b I C) (A : Ports b → C → Bool)
    (h : ∀ i, good (H := 128) M 96 (Fintype.card C) (group b i) A) :
    (assign G A).Sends M := by
  intro i u t ht
  obtain ⟨c,hc⟩ := ht
  have hm := NeZero.pos M
  have he := h i t (card_le_univ _) ⟨c,by omega⟩
  rw [group_card,group,filter_image,card_image_of_injective _ (group_inj i)] at he
  simpa only [Net.scalar,assign,sum_filter,project] using he

omit [NeZero p] [Fintype I] in
theorem detects [Nonempty C] (G : Net p b I C) (A : Ports b → C → Bool)
    (h : good (H := 8192) M 1024 T univ (trans _ _ A)) :
    (assign G A).Detects M T := by
  intro v t ht hh
  obtain ⟨e,he⟩ := hh
  have hu := h t ht ⟨e,by omega⟩
  rw [card_univ] at hu
  have hp := Fintype.card_pos (α := C)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 <
      (univ.filter fun i => M < 8192*mag (project t (trans _ _ A i))).card by omega)
  refine ⟨c,?_⟩
  simpa [Net.collect,assign,project,trans] using (mem_filter.mp hc).2

end UnitaryQFT.Product.Cyclic.Port
