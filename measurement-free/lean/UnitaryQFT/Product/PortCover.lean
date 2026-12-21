import UnitaryQFT.Product.PortGrid

noncomputable section
namespace UnitaryQFT.Product.Cyclic.Port
open Finset
open scoped Classical
variable {M K L H : ℕ} [NeZero M] {C P : Type} [Fintype C] [Fintype P]

def volume (C : Type) [Fintype C] (L : ℕ) := (1+Fintype.card C*mesh C)^L

theorem cover (M K L : ℕ) [NeZero M] (C : Type) [Fintype C] :
    ∃ S : Finset (C → ZMod M), S.card ≤ volume C L ∧
      (∀ u ∈ S, ∃ c, 2*M < K*mag (u c)) ∧
      ∀ t : C → ZMod M, thin t ≤ L → (∃ c, 2*M < K*mag (t c)) →
        ∃ u ∈ S, cell (mesh C) ∘ t = cell (mesh C) ∘ u := by
  let A := univ.filter (fun t : C → ZMod M => thin t ≤ L ∧ ∃ c, 2*M < K*mag (t c))
  let f := fun t : C → ZMod M => cell (mesh C) ∘ t
  let B := A.image f
  have hc : B.card ≤ volume C L := by
    refine le_trans (card_le_card ?_) (thin_count L (mesh C) C)
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    refine mem_filter.mpr ⟨mem_univ _,le_trans (card_le_card ?_) (mem_filter.mp ht).2.1⟩
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun hh => (mem_filter.mp hi).2 ?_⟩
    apply Fin.ext
    simp [f,hh,cell]
  have hw (z : B) : ∃ t ∈ A, f t = z.val := mem_image.mp z.property
  choose r hr he using hw
  refine ⟨univ.image r,card_image_le.trans (by simpa using hc),?_,?_⟩
  · intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp (hr z)).2.2
  · intro t h ht
    let j : B := ⟨f t,mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,h,ht⟩,rfl⟩⟩
    exact ⟨r j,mem_image.mpr ⟨_,mem_univ _,rfl⟩,(he j).symm⟩

def good (M K L : ℕ) [NeZero M] (S : Finset P) (A : P → C → Bool) :=
  ∀ t : C → ZMod M, thin t ≤ L → (∃ c, 2*M < K*mag (t c)) →
    S.card ≤ 4*(S.filter fun i => M < H*mag (project t (A i))).card

theorem cover_cost [DecidableEq C] [DecidableEq P] (L : ℕ) (S : Finset P) (sep : 65536*K+K*H ≤ 65536*H) (hH : 0 < H) :
    ∃ f : (P → C → Bool) → ℝ, (∀ A, 0 ≤ f A) ∧
      (∑ A, f A) ≤ (volume C L : ℝ) * (15/16)^S.card * Fintype.card (P → C → Bool) ∧
      ∀ A, f A < 1 → good (H := H) (C := C) M K L S A := by
  obtain ⟨U,hu,hc,he⟩ := cover M K L C
  refine ⟨fun A => ∑ t ∈ U, cost S K t A,fun A => sum_nonneg (fun _ _ => cost_pos ..),?_,?_⟩
  · rw [sum_comm]
    apply (sum_le_sum (fun t ht => cost_sum S t (hc t ht))).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    gcongr
  intro A h t ht hh
  obtain ⟨u,hu,he⟩ := he t ht hh
  have hs : cost S K u A < 1 := lt_of_le_of_lt (single_le_sum
    (f := fun z => cost S K z A) (fun _ _ => cost_pos ..) hu) h
  refine (many S K u A hs).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro i hi
  refine mem_filter.mpr ⟨(mem_filter.mp hi).1,?_⟩
  have hl := (mem_filter.mp hi).2
  have hdiff := project_close u t he.symm (A i)
  have htri := mag_add (project u (A i) - project t (A i)) (project t (A i))
  rw [sub_add_cancel] at htri
  by_contra! hle
  have hx := Nat.mul_le_mul_left (K*H) hdiff.le
  have hy := Nat.mul_le_mul_left (65536*K) hle
  have hz := Nat.mul_le_mul_right M sep
  have hw := Nat.mul_lt_mul_of_pos_left hl (show 0 < 65536*H by positivity)
  nlinarith only [hx,hy,hz,hw,Nat.mul_le_mul_left (65536*K*H) htri]

end UnitaryQFT.Product.Cyclic.Port
