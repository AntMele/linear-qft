import UnitaryQFT.Amplifier.Work

/-! The gate lists and the charged work use a single evaluation of the short program. The input guarantee here concerns its zero block, before the final calibration. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open Exact.Run
variable {K A G d : ℕ}

def generate (f : Program) (K n m : ℕ) (hn : 0 < n) : Charged (Output n) :=
  let b := width (7*K) n m
  let s := finalize (f (2*b))
  let t := (blocks (7*K) n m hn).2
  ⟨produce t s.out,s.cost + Listing.work s.out.gates t⟩

theorem Prepared.generate_correct {f : Program} (h : Prepared f K G A d) (hk : 0 < K) (hd : 1 ≤ d) :
    ∃ C T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε → ε < 1 →
      let m := precision ε
      let r := generate f K n m hn
      r.out.Valid m C ε ∧ r.cost ≤ T*(n*digits n+m*digits m^d) := by
  obtain ⟨ha,hb⟩ := h.short hk hd
  exact Listing.reduce ha (by omega) hd (cost:=fun P => (finalize (f P)).cost) hb

/-- Turn the sufficiently-large-width form of the construction into
one threshold coefficient. There is no search at small input widths,
since the outer algorithm chooses its first block above the threshold. -/
theorem sufficiently_large {f : Program} {p₀ k₀ : ℕ} (hk : 0 < k₀) (hd : 1 ≤ d)
    (h : ∀ p ≥ p₀, let P := 2^p
                   Raw (f P).out G (P/k₀) ∧ (f P).cost ≤ A*quasi d P) :
    ∃ K C T : ℕ, ∀ n : ℕ, ∀ hn : 0 < n, ∀ ε : ℝ, 0 < ε → ε < 1 →
      let m := precision ε
      let r := generate f K n m hn
      r.out.Valid m C ε ∧ r.cost ≤ T*(n*digits n+m*digits m^d) := by
  let K := 2^p₀ + k₀
  refine ⟨K,Prepared.generate_correct (A:=A) (G:=G) ?_ (Nat.add_pos_right _ hk) hd⟩
  rintro P k ⟨p,hp⟩ hs
  have ht := (Nat.le_mul_of_pos_right K (by omega : 0 < k+1)).trans hs
  have hp₀ : p₀ ≤ p := by
    by_contra! hlt
    have hm : 2^p < (2:ℕ)^p₀ := Nat.pow_lt_pow_right (by decide) hlt
    exact hm.not_ge ((Nat.le_add_right _ k₀).trans (hp ▸ ht))
  have he : k ≤ P/k₀ := by
    apply (Nat.le_div_iff_mul_le hk).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul (Nat.le_add_left k₀ (2^p₀)) (Nat.le_succ k)).trans hs
  have hh : Raw (f P).out G (P/k₀) ∧ (f P).cost ≤ A*quasi d P := hp.symm ▸ h p hp₀
  exact ⟨⟨hh.1.1,hh.1.2.1,hh.1.2.2.trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he))⟩,hh.2⟩

end UnitaryQFT.Preprocessing.Amplifier
