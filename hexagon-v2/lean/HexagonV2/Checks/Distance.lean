import HexagonV2.Network.Family
import HexagonV2.Overlap.Fourier

/-!
# Which sums we compare

A binary distance guarantee suffices at every word width. We keep the
linear bound on the number of additions both for the encoder and for
the transpose required by phase kickback.
-/

noncomputable section
namespace HexagonV2.Checks
open HexagonV2.Overlap LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate

variable {I J : Type} [Fintype I] [Fintype J] {s t : ℕ}

def encode (E : Matrix J I ℤ) (x : I → Word s) : J → Word s :=
  (E.map (Int.cast : ℤ → Word s)) *ᵥ x

def errors {A : Type} [DecidableEq A] (x y : J → A) :=
  univ.filter (fun j => x j ≠ y j)

theorem errors_lift (x y : J → Word s) (u : J → ℤ)
    (hu : ∀ j, (u j : Word s) = x j - y j) :
    errors x y = Batch.supp s u := by
  ext j
  simp only [errors,mem_filter,mem_univ,true_and,Batch.mem_supp]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (u j) (2^s)
  rw [hu,sub_eq_zero] at h
  push_cast at h
  exact not_congr h

theorem encoded_diff (E : Matrix J I ℤ) (x y : I → Word s) (u : I → ℤ)
    (hu : ∀ i, (u i : Word s) = x i - y i) :
    errors (encode E x) (encode E y) = Batch.supp s (E *ᵥ u) := by
  apply errors_lift
  intro j
  rw [encode,encode,← Pi.sub_apply,← mulVec_sub]
  simp [mulVec,dotProduct,hu]

def separates (E : Matrix J I ℤ) (s t : ℕ) :=
  ∀ x y : I → Word s, x ≠ y → 2*t < (errors (encode E x) (encode E y)).card

theorem separates_of_binary (s : ℕ) {E : Matrix J I ℤ} (h : Batch.BinaryDistance E (2*t)) :
    separates E s t := by
  intro x y he
  let w (i : I) := (x i).val - ((y i).val : ℤ)
  have hw (i : I) : (w i : Word s) = x i - y i := by simp [w]
  rw [encoded_diff E x y w hw]
  apply Batch.lift_distance h
  rw [← errors_lift x y w hw]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  exact nonempty_iff_ne_empty.mp ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩

/-- The same integer matrix works for every s. No asymptotic cost
for the output width is hidden in the choice of s. -/
theorem codes :
    ∃ (δ : ℝ) (C : ℕ), 0 < δ ∧ ∀ (I : Type) [Fintype I] [Nonempty I],
      ∃ (J : Type) (_ : Fintype J) (E : Matrix J I ℤ) (t : ℕ),
      Fintype.card J ≤ C * Fintype.card I ∧
      HexagonV2.Network.Certificate E C ∧
      δ * Fintype.card I ≤ (t:ℝ)+1 ∧ ∀ s, separates E s t := by
  obtain ⟨η,C,hη,h⟩ := HexagonV2.Network.staged_encoder
  refine ⟨η/4,C,by positivity,?_⟩
  intro I _ _
  obtain ⟨J,f,E,hc,hb,hd⟩ := h I
  let x := η / 4 * Fintype.card I
  let t := ⌊x⌋₊
  have hh : 0 < (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨J,f,E,t,hc,hb,(Nat.lt_floor_add_one x).le,fun s => separates_of_binary s ?_⟩
  apply hd.toBinary
  have hf : (t:ℝ) ≤ η/4 * Fintype.card I := Nat.floor_le (by positivity)
  push_cast; nlinarith

end HexagonV2.Checks
