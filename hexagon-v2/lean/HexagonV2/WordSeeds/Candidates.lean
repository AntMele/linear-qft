import HexagonV2.WordSeeds.Family

/-!
# Trials for the directly amplified circuit

The product scan is the only varying input to this list of trials.
The reader is generated independently and is shared by every entry.
Even a failed trial has linear width and gate count.
-/

namespace HexagonV2.WordSeeds
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Twirl
open Bootstrap Calibration
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {w a b c C D F g i j k l m n p q r s t u : ℕ}

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 1000000

def Bounded (v : Listing.Source s) (b : ℕ) :=
  v.workBits ≤ b ∧ v.gates.length ≤ b

theorem Bounded.mono {v : Listing.Source s} (h : Bounded v b) (hb : b ≤ a) : Bounded v a :=
  ⟨h.1.trans hb,h.2.trans hb⟩

private theorem chosen_mem {f : SeedMaker.Family} {h : ℕ} (u : f.Valid s w h n t m) :
    SeedMaker.chosen u ∈ SeedMaker.tries u := by
  have he := (SeedMaker.chosen_fits u).1
  unfold SeedMaker.chosen at he ⊢
  cases hx : (SeedMaker.tries u).find? (SeedMaker.check s) with
  | none =>
    rw [hx] at he
    change 2*s ≤ 0 at he
    have := u.source
    omega
  | some Y => exact List.mem_of_find?_eq_some hx

namespace Settings

variable (R : Settings)

def products (s l : ℕ) : List ProductList := SeedMaker.tries (R.phase.ok _ (R.start s l))

def productExponent := SeedMaker.rate R.phase.scheme * R.phase.scheme.multiplier * R.padding

theorem product_mem (s l : ℕ) : R.productList s l ∈ R.products s l := by
  rw [productList,SeedMaker.Settings.make,dif_pos (R.start s l)]
  exact chosen_mem _

theorem product_count (hs : 0 < s) (l : ℕ) :
    (R.products s l).length ≤ 2^(R.productExponent*(s+l)) := by
  have h := R.phase.ok _ (R.start s l)
  have hc := SeedMaker.trials h
  refine hc.trans (Nat.pow_le_pow_right (by decide) ?_)
  rw [h.scale,← mul_assoc,productExponent,mul_assoc _ R.padding]
  exact Nat.mul_le_mul_left _ (R.upper hs l)

theorem product_bounds {Y : ProductList} (hY : Y ∈ R.products s l) :
    2*R.width s l ≤ Y.width ∧ Y.width ≤ R.phase.budget*R.width s l ∧
    Y.gates.length ≤ R.phase.budget*R.width s l := by
  obtain ⟨hl,hh,hg⟩ := SeedMaker.candidate_size (R.phase.ok _ (R.start s l)) hY
  have h := Nat.mul_le_mul_right (R.width s l)
    (show R.phase.scheme.budget ≤ R.phase.budget from le_max_left ..)
  exact ⟨hl,hh.trans h,hg.trans h⟩

def trials (s l : ℕ) : List (Listing.Source s) :=
  (R.products s l).map fun X => asList (wordCircuit X (R.reading s) (R.width s l))

theorem trial_mem (s l : ℕ) : R.direct s l ∈ R.trials s l :=
  List.mem_map.mpr ⟨_,R.product_mem s l,rfl⟩

theorem trial_count (hs : 0 < s) (l : ℕ) :
    (R.trials s l).length ≤ 2^(R.productExponent*(s+l)) := by
  rw [trials,List.length_map]
  exact R.product_count hs l

theorem trial_size (hs : 0 < s) {v : Listing.Source s} (h : v ∈ R.trials s l) :
    Bounded v (R.factor*(s+l)) := by
  obtain ⟨X,hX,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,hw,hg⟩ := R.product_bounds hX
  have hv := R.fit_reader hs
  have ht := R.lower s l
  have hu := wordCircuit_bounded hw hg hv.1 hv.2.1 (by omega) (by omega)
  rw [factor,mul_assoc]
  have hc := hu.mono (Nat.mul_le_mul_left _ (R.upper hs l))
  exact ⟨hc.space,hc.compile (wordOrder s)⟩

end Settings

end HexagonV2.WordSeeds
