import UnitaryQFT.Product.ModularTrial

/-! Arrange the significant chunk pairs on the logical inputs of the
cyclic trial. Inactive pairs and padded slots contribute zero to the
cyclic product. The correction retains every term of the original sum. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed
open Finset Matrix LinearQFT Modular
variable {M s p q n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def correction (s p M q : ℕ) (z : Shift s) : ℝ :=
  ∑ w : Fin ((s+q-1)/q) × Fin ((s+q-1)/q),
    Product.remainder s p M (q*w.1.val+q*w.2.val)
      (part q z.1.val w.1.val).val (part q z.2.val w.2.val).val

private theorem covers (hq : 0 < q) (x : Word s) :
    ∑ i : Fin ((s+q-1)/q), 2^(q*i.val)*(part q x.val i.val).val = x.val := by
  let r := (s+q-1)/q
  have hs : s ≤ q*r := by
    have hh := Nat.lt_mul_div_succ (s+q-1) hq
    rw [Nat.mul_succ] at hh
    unfold r
    omega
  have hh := word_decomposition q r (x.val : Word (q*r))
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le
    (Nat.pow_le_pow_right (by decide) hs))] at hh
  simp only [part_val,pow_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i => (2^q)^i * wordDigit q x.val i) r).trans hh

private def pairs (s p q n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun w => q*w.1.val+q*w.2.val < s ∧ s ≤ p+(q*w.1.val+q*w.2.val))

private theorem pairs_size (hu : p ≤ 8*q) (s n : ℕ) :
    (pairs s p q n).card ≤ 9*n := by
  rw [pairs,card_filter,Fintype.sum_prod_type]
  have h (i : Fin n) :
      ∑ j : Fin n, (if q*i.val+q*j.val < s ∧ s ≤ p+(q*i.val+q*j.val) then 1 else 0 : ℕ)
        ≤ 9 := by
    have hp := partners q s p i.val hu (range n)
    rw [card_filter] at hp
    simp only [mul_add] at hp
    exact (Fin.sum_univ_eq_sum_range (fun j =>
      if q*i.val+q*j < s ∧ s ≤ p+(q*i.val+q*j) then 1 else 0) n).le.trans hp
  exact (sum_le_sum (s := univ) (fun i _ => h i)).trans (by simp [mul_comm])

/-- The same layout works for every input. An unused slot has
offset s, so its contribution vanishes. -/
private theorem layout (s : ℕ) (hu : p ≤ 8*q) (hi : 9*n ≤ Fintype.card I) :
    ∃ a b t : I → ℕ, ∀ {A : Type} [AddCommMonoid A] (f : ℕ → ℕ → ℕ → A),
      (∀ i j d, ¬(d < s ∧ s ≤ p+d) → f i j d = 0) →
      ∑ i, f (a i) (b i) (t i) =
        ∑ w : Fin n × Fin n, f w.1.val w.2.val (q*w.1.val+q*w.2.val) := by
  let S := pairs s p q n
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card I by
      rw [Fintype.card_coe]
      exact (pairs_size hu s n).trans hi)
  let a := Function.extend e (fun w => w.val.1.val) (fun _ => 0)
  let b := Function.extend e (fun w => w.val.2.val) (fun _ => 0)
  let t := Function.extend e (fun w => q*w.val.1.val+q*w.val.2.val) (fun _ => s)
  refine ⟨a,b,t,?_⟩
  intro A _ f hf
  let F (w : Fin n × Fin n) := f w.1.val w.2.val (q*w.1.val+q*w.2.val)
  calc
    _ = ∑ i ∈ S.attach.image e, f (a i) (b i) (t i) := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ h
      have hh : ¬∃ w, e w = i := fun ⟨w,hw⟩ => h (mem_image.mpr ⟨w,mem_attach _ _,hw⟩)
      rw [show t i = s from Function.extend_apply' _ _ _ hh]
      exact hf _ _ _ (by simp)
    _ = ∑ w ∈ S.attach, F w.val := by
      rw [sum_image e.injective.injOn]
      simp only [a,b,t,e.injective.extend_apply,F]
    _ = ∑ w ∈ S, F w := sum_attach _ _
    _ = ∑ w, F w := by
      apply sum_subset (subset_univ _)
      intro w _ hw
      exact hf _ _ _ (fun h => hw (mem_filter.mpr ⟨mem_univ _,h⟩))

/-- The remaining error is precisely the error of implementing the
correction phase, including the terms omitted by the cyclic layer. -/
theorem chunk_wiring [NeZero M] (hp : M+1 = 2^p) (hq : 0 < q) (hl : q ≤ p)
    (hu : p ≤ 8*q) (hi : 9*((s+q-1)/q) ≤ Fintype.card I) :
    ∃ x y : Shift s → Grid M I, Wired p x ∧ Wired p y ∧
      ∀ z (c : ℂ), ‖c * wave (x z) (y z) - χ (z.1*z.2)‖ =
        ‖c - turn (correction s p M q z)‖ := by
  obtain ⟨a,b,t,he⟩ := layout s hu hi
  obtain ⟨hx,hy⟩ := wired_chunks (s := s) hp hl a b t
  refine ⟨_,_,hx,hy,?_⟩
  intro z c
  let r := (s+q-1)/q
  let X (i : ℕ) := (part q z.1.val i).val
  let Y (j : ℕ) := (part q z.2.val j).val
  let f (i j d : ℕ) := (Product.rotate s p d (X i) : ZMod M) * (Y j : ZMod M)
  have hh : ∑ i, f (a i) (b i) (t i) =
      ∑ w : Fin r × Fin r, f w.1.val w.2.val (q*w.1.val+q*w.2.val) :=
    he f (by intro i j d h; simp [f,Product.rotate,h])
  have prod := pair_decomposition z.1 z.2
    (fun i : Fin r => q*i.val) (fun i => X i.val)
    (fun i : Fin r => q*i.val) (fun i => Y i.val) (covers hq z.1) (covers hq z.2)
  change ‖c * ZMod.stdAddChar (∑ i, f (a i) (b i) (t i)) - χ (z.1*z.2)‖ = _
  rw [hh]
  exact chunk_error hp z.1 z.2 _ _ _ prod c

end UnitaryQFT.Product.Cyclic.Fixed
