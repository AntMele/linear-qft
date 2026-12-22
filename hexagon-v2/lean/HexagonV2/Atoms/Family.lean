import HexagonV2.Atoms.Coefficient
import HexagonV2.Atoms.Bits

/-!
# The correction as a family of small complex numbers

Summing the items over all groups gives the correction generator. Each
admissible item belongs to exactly one group, determined by the position
of its word. The accepted frequency range ensures that the selectors
read the correct signs.
-/

noncomputable section
namespace HexagonV2.Atoms
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Correction
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D : ℕ}

open UnitaryQFT HexagonV2.Overlap

theorem amplitude_matches (ht : t+3 ≤ q) (hq : q*(g+1) = 2^p)
    (x y : Data q g) (hk : Overlap.valid (2^t) y.2) (d : Index q t g) :
    Grouped.angle * amplitude x y (encode p d) =
      (tests q t g).asTests.coeff d * (tests q t g).asTests.output d y *
        (tests q t g).asTests.input d x := by
  have ht' : t < q := by omega
  simp only [amplitude, low_matches ht' hq, high_matches ht' hq y hk, Taylor.BitTests.asTests]
  cases (tests q t g).input d x <;> cases (tests q t g).output d y <;>
    simp [coeff_matches ht hq]

theorem groups (hq : q*(g+1) = 2^p) (hm : m*2^D = 2^p)
    (t : ℕ) (x y : Data q g) (d : Item p) :
    (∑ i : Fin m, part t D i.val x y d) =
      if admitted q t g d then amplitude x y d else 0 := by
  by_cases h : admitted q t g d
  · have hb := index_bound hq ⟨word d,h.1⟩
    have hlt : q*word d/2^D < m :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [hm]; exact hb)
    let i : Fin m := ⟨_,hlt⟩
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [part, legal_iff, h, i]
    · intro l _ hi
      exact if_neg fun he => hi (Fin.ext ((legal_iff d q t g D l.val).mp he).2.symm)
  · simp [part, legal_iff, h]

theorem sum_arg (ht : t+3 ≤ q) (hq : q*(g+1) = 2^p) (hm : m*2^D = 2^p)
    (x y : Data q g) (hk : Overlap.valid (2^t) y.2) :
    (∑ i : Fin m, Grouped.angle * argument p t D x y i) =
      (tests q t g).asTests.generator y x := by
  have ht' : t < q := by omega
  unfold argument
  rw [← mul_sum, sum_comm]
  simp_rw [groups hq hm]
  rw [← sum_filter, mul_sum, Taylor.Tests.generator, Matrix.of_apply]
  symm
  refine sum_bij (fun d _ => encode p d)
    (fun d _ => mem_filter.mpr ⟨mem_univ _,encoded ht' hq d⟩)
    (fun _ _ _ _ e => encode_injective ht' hq e) ?_ ?_
  · intro d hd
    obtain ⟨v,hv⟩ := encode_surj (mem_filter.mp hd).2
    exact ⟨v,mem_univ _,hv⟩
  · intro d _
    exact (amplitude_matches ht hq x y hk d).symm

theorem family (hp : 16 ≤ p) (hqt : t+128*p ≤ q) (hq : q*(g+1) = 2^p)
    (hm : m*2^D = 2^p) (x y : Data q g)
    (hd : allowed (2^t) x.2) (hk : Overlap.valid (2^t) y.2) :
    ∃ z : Fin m → ℂ, Grouped.Small p z ∧
      (∀ i, ∑ a : Label p, term t D x y i a = Grouped.scale p * z i) ∧
      Complex.exp (∑ i, Grouped.angle * z i) = turn (Overlap.residual x y) := by
  refine ⟨argument p t D x y, small hp hqt m D x y, term_sum t D x y, ?_⟩
  rw [sum_arg (by omega : t+3 ≤ q) hq hm x y hk, Correction.generator x y hd hk]
  unfold turn phase tau
  push_cast
  ring_nf

end HexagonV2.Atoms
