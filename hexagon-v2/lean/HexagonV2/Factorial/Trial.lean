import HexagonV2.Factorial.Series

/-!
# Geometric factors from independent threshold comparisons

At length `J` the proposed weakly increasing list specifies the thresholds.
A fresh uniform word is compared with each threshold. The list is retained
only if every threshold lies below the degree of the group.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

/-- All independent draws must be strictly below their respective thresholds. -/
def passes (s z : Fin J → Word p) : Prop := ∀ i, (z i).val < (s i).val

def valid (j : ℕ) (s : Fin J → Word p) : Prop :=
  Monotone (fun i => (s i).val) ∧ ∀ i, (s i).val < j

/-- Each occurrence contributes four further bits of exponent per bit of width. -/
def trial (p : ℕ) (s : Fin J → Word p) : ℂ :=
  avg (fun z : Fin J → Word p => if passes s z then 1 else 0) / 2^(4*p*J)

def series (p j J : ℕ) : ℂ :=
  ∑ s : Fin J → Word p, if valid j s then trial p s else 0

theorem avg_less (hj : j ≤ 2^p) :
    avg (fun z : Word p => if z.val < j then (1:ℂ) else 0) = (j:ℂ)/2^p := by
  have he : {i ∈ range (2^p) | i < j} = range j := by
    ext i
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    exact fun h => h.trans_le hj
  rw [avg_words, Series.Parts.word_sum (fun i => if i < j then (1:ℂ) else 0),
    sum_boole, he, card_range]

theorem avg_passes (s : Fin J → Word p) :
    avg (fun z => if passes s z then (1:ℂ) else 0) = ∏ i, ((s i).val:ℂ)/2^p := by
  let f (i : Fin J) (z : Word p) : ℂ := if z.val < (s i).val then 1 else 0
  have he (z : Fin J → Word p) :
      (if passes s z then (1:ℂ) else 0) = ∏ i, f i (z i) := by
    simp only [f, Fintype.prod_ite_zero, prod_const_one, passes]
    split_ifs <;> rfl
  simp_rw [he]
  rw [Lottery.avg_prod (X:=fun _ => Word p) f]
  exact prod_congr rfl fun i _ => avg_less (ZMod.val_lt (s i)).le

/-- Using the same threshold `b` times yields the probability in the paper. -/
theorem avg_repeated (b : ℕ) (hj : j < 2^p) :
    avg (fun z : Fin b → Word p => if ∀ i, (z i).val < j then (1:ℂ) else 0) =
      ((j:ℂ) / 2^p)^b := by
  simpa only [passes, ZMod.val_natCast_of_lt hj, prod_const, card_univ, Fintype.card_fin]
    using avg_passes (fun _ : Fin b => (j:Word p))

theorem trial_eq (s : Fin J → Word p) :
    trial p s = ∏ i, ((s i).val:ℂ) / 2^(5*p) := by
  rw [trial, avg_passes]
  simp only [prod_div_distrib, prod_const, card_univ, Fintype.card_fin,
    div_div, ← pow_mul, ← pow_add]
  ring_nf

theorem series_eq (hj : j ≤ 2^p) (J : ℕ) :
    series p j J = weak (fun i : Fin j => (i.val:ℂ) / 2^(5*p)) J := by
  rw [series, ← sum_filter, weak]
  symm
  let cast (s : Fin J → Fin j) : Fin J → Word p := fun i => (s i).val
  have hv (s : Fin J → Fin j) (i : Fin J) : (cast s i).val = (s i).val :=
    ZMod.val_natCast_of_lt ((s i).isLt.trans_le hj)
  refine sum_bij (fun s _ => cast s) ?_ ?_ ?_ ?_
  · intro s hs
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [valid, hv]
    exact ⟨fun _ _ h => (mem_filter.mp hs).2 h, fun i => (s i).isLt⟩
  · intro s _ t _ h
    exact funext fun i => Fin.ext ((hv s i).symm.trans
      ((congrArg ZMod.val (congrFun h i)).trans (hv t i)))
  · intro t ht
    obtain ⟨hm, hb⟩ := (mem_filter.mp ht).2
    exact ⟨fun i => ⟨(t i).val, hb i⟩, mem_filter.mpr ⟨mem_univ _, fun _ _ h => hm h⟩,
      funext fun i => ZMod.natCast_zmod_val (t i)⟩
  · intro s _
    dsimp only
    rw [trial_eq]
    simp only [hv]

/-- The geometric expansion with the key width `3*p` of the manuscript. -/
theorem manuscript (hj : j ≤ 2^p) :
    keyProb (3*p) j * (∏ i : Fin j, ∑' b : ℕ,
      ((i.val:ℂ)/2^p)^b / 2^(2*p*b)) = 1 / (↑j.factorial : ℂ) := by
  have hp : (2:ℕ)^p ≤ 2^(3*p) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [← factorial (hj.trans hp)]
  refine congrArg (keyProb (3*p) j * ·) (prod_congr rfl fun i _ => ?_)
  have hl : ‖(i.val:ℂ)/2^(3*p)‖ < 1 := by
    rw [norm_div, Complex.norm_natCast, norm_pow, Complex.norm_ofNat,
      div_lt_one (by positivity)]
    exact_mod_cast i.isLt.trans_le (hj.trans hp)
  rw [← (hasSum_geometric_of_norm_lt_one hl).tsum_eq]
  refine tsum_congr fun b => ?_
  rw [pow_mul 2 (2*p) b, ← div_pow, div_div, ← pow_add, show p+2*p=3*p by omega]

end HexagonV2.Factorial
