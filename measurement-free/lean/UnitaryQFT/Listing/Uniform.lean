import UnitaryQFT.Listing.Build
import UnitaryQFT.Classical.Uniform

/-! A uniform reduction to the generator in Lemma III.2. The last
theorem instantiates it with a terminating search. Its time bound
covers everything after that search, including both output streams. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)


def ShortGenerator (f : ∀ P : ℕ, Source P) (K G : ℕ) : Prop :=
  ∀ P k : ℕ, (∃ p : ℕ, P = 2^p) → K*(k+1) ≤ P → (f P).Spec G k

variable {f : ∀ P : ℕ, Source P} {K G n m A d : ℕ} {ε : ℝ}

theorem ShortGenerator.valid (h : ShortGenerator f K G) (hk : 0 < K)
    (hn : 0 < n) (he : 1/(2:ℝ)^m ≤ ε) :
    (build f K n m hn).Valid m (budget K G) ε := by
  obtain ⟨hp,hs,hl,hb⟩ := scale hk hn m
  exact produce_valid _ (h _ _ hp hs) hl hb he

theorem ShortGenerator.outer (h : ShortGenerator f K G) (hk : 0 < K) :
    ∃ T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ m : ℕ, 0 < m →
      overhead f K n m hn ≤ T*(n*digits n+m*digits m) := by
  obtain ⟨T,ht⟩ := time K G 0 1 hk le_rfl
  refine ⟨T,fun n hn m hm => ?_⟩
  obtain ⟨hp,hs,_⟩ := scale hk hn m
  have hh := h _ _ hp hs
  simpa only [zero_add,pow_one] using ht hm (blocks K n m hn).2 _ 0 hh.1 hh.2.1 (by simp)

theorem reduce (h : ShortGenerator f K G) (hk : 0 < K) (hd : 1 ≤ d)
    {cost : ℕ → ℕ}
    (ht : ∀ P : ℕ, (∃ p : ℕ, P = 2^p) → K ≤ P → cost P ≤ A * quasi d P) :
    ∃ C T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε → ε < 1 →
      let m := precision ε
      (build f K n m hn).Valid m C ε ∧
      cost (2*width K n m) + overhead f K n m hn ≤ T*(n*digits n+m*digits m^d) := by
  obtain ⟨T,hT⟩ := time K G A d hk hd
  refine ⟨budget K G,T,fun n hn ε he hu => ?_⟩
  intro m
  have hε := precision_spec he
  have hm : 0 < m := by
    by_contra! h'
    have hz : precision ε = 0 := Nat.eq_zero_of_le_zero h'
    rw [hz,pow_zero,div_one] at hε
    exact hu.not_ge hε
  obtain ⟨hp,hs,_⟩ := scale hk hn m
  have hh := h _ _ hp hs
  have hl := (Nat.le_mul_of_pos_right K (by omega : 0 < bits n m + 4 + 1)).trans hs
  exact ⟨h.valid hk hn hε,hT hm (blocks K n m hn).2 _ _ hh.1 hh.2.1 (ht _ hp hl)⟩

/-- An executable test of the reduction with a source that is known to
terminate, without assuming the missing short-circuit time bound. -/
def exhaustive (P : ℕ) : Source P := ⟨Generate.aux P P,Generate.plain P P⟩

theorem exhaustive_spec : ∃ G, ShortGenerator exhaustive 1 G := by
  obtain ⟨C,h⟩ := Generate.uniform
  refine ⟨C*2,fun P k _ hs => ?_⟩
  have hp : 0 < P := by omega
  obtain ⟨ha,hg,_,hu,_⟩ := h P hp P _ le_rfl
  have he : 1/(2:ℝ)^P/2 ≤ 1/(2:ℝ)^k :=
    (div_le_self (by positivity) (by norm_num)).trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega)))
  have hb : bits P P ≤ 2*P := by have := (bit_range hp P).2;omega
  rw [Source.Spec,mul_assoc]
  refine ⟨ha.trans (Nat.mul_le_mul_left _ hb),hg.trans (Nat.mul_le_mul_left _ (by omega)),?_⟩
  rw [line_eq]
  exact Near.mono ((operator_error_iff _ _ (by positivity)).mpr hu.joint) he

theorem assembled :
    ∃ C T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ m : ℕ, 0 < m →
      ∀ ε : ℝ, 1/(2:ℝ)^m ≤ ε →
      (build exhaustive 1 n m hn).Valid m C ε ∧
      overhead exhaustive 1 n m hn ≤ T*(n*digits n+m*digits m) := by
  obtain ⟨G,h⟩ := exhaustive_spec
  obtain ⟨T,ht⟩ := h.outer (by decide)
  exact ⟨budget 1 G,T,fun n hn m hm _ he => ⟨h.valid (by decide) hn he,ht n hn m hm⟩⟩

end UnitaryQFT.Preprocessing.Listing
