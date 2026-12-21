import UnitaryQFT.Product.Translations

/-! Existence of all five matchings and their binary columns, using a
size-dependent mixing allowance. No graph existence premise is needed.
The range 4np < exp(g²/32) limits this translation-based construction. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset
open scoped Classical
variable {n p b g M k N : ℕ} [NeZero p] {C : Type} [Fintype C]

theorem shifts [NeZero n] (hg : 0 < g) (hd : g^2 ≤ b)
    (hc : 4*(n:ℝ)*p < Real.exp ((g:ℝ)^2/32)) :
    ∃ s : Ports b → Pair n p, ∀ i, ∀ u : Pair n p, u ≠ 0 →
      ‖∑ l : Fin (degree b i), phi u (s ⟨i,l⟩)‖ ≤ g*Real.sqrt (degree b i) := by
  let J := {u : Pair n p // u ≠ 0}
  have hj : 4*(Fintype.card J:ℝ) < Real.exp ((g:ℝ)^2/32) := by
    have hu : Fintype.card J ≤ n*p := by
      simpa only [Pair,Fintype.card_prod,ZMod.card] using Fintype.card_subtype_le
        (fun u : Pair n p => u ≠ 0)
    apply lt_of_le_of_lt _ hc
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by norm_num)
  have he (i : Fin 5) : g^2 ≤ degree b i := by
    apply hd.trans
    refine Fin.cases ?_ (fun _ => ?_) i
    · simp only [degree,Fin.cases_zero]; nlinarith
    · simp [degree]
  have hs (i : Fin 5) := simultaneous_norm (fun u : J => phi u.1) (fun u => phi_norm _)
    (fun u => phi_sum _ u.2) hg (he i) hj
  choose s h using hs
  exact ⟨fun z => s z.1 z.2, fun i u hu => h i ⟨u,hu⟩⟩

theorem graph_exists [NeZero n] (hg : 0 < g) (hd : g^2 ≤ b)
    (hc : 4*(n:ℝ)*p < Real.exp ((g:ℝ)^2/32)) (C : Type) :
    ∃ G : Net p b (Fin n) C, G.Mix g := by
  obtain ⟨s,hs⟩ := shifts hg hd hc
  let e : Fin n ≃ ZMod n := Fintype.equivOfCardEq (by simp [ZMod.card])
  exact ⟨graph e s C, Net.mix_of_spectral _ (energy e s hs)⟩

def blank (p b n : ℕ) (C : Type) : Net p b (Fin n) C where
  src _ := Equiv.refl _
  shift _ _ := 0
  alpha _ _ := ∅
  beta _ _ := ∅

theorem graphs (hg : 0 < g) (hd : g^2 ≤ b)
    (hc : 4*(N:ℝ)*p < Real.exp ((g:ℝ)^2/32)) (C : Type) :
    ∃ G : ∀ i, Net p b (Fin i) C, ∀ n, 0 < n → n ≤ N → (G n).Mix g := by
  have he (n : ℕ) : ∃ G : Net p b (Fin n) C, (0 < n → n ≤ N → G.Mix g) := by
    by_cases h : 0 < n ∧ n ≤ N
    · haveI : NeZero n := ⟨h.1.ne'⟩
      obtain ⟨G,hh⟩ := graph_exists (n := n) hg hd (lt_of_le_of_lt (by gcongr; exact h.2) hc) C
      exact ⟨G,fun _ _ => hh⟩
    exact ⟨blank ..,fun hp hn => (h ⟨hp,hn⟩).elim⟩
  exact Classical.axiomOfChoice he

theorem tables [NeZero M] (hk : 1048576 ≤ k) (hb : k^12 ≤ b) (hupp : b ≤ 2^k)
    (hc : Fintype.card C = (2*k)^10)
    (hn : 4*(N:ℝ)*p < Real.exp (((k^2:ℕ):ℝ)^2/32)) :
    ∃ G : ∀ i, Net p b (Fin i) C, ∀ n, 0 < n → n ≤ N →
      (G n).Mix (k^2) ∧ (G n).Sends M ∧ (G n).Detects M ((2*k)^6) ∧
        (G n).rev.Sends M ∧ (G n).rev.Detects M ((2*k)^6) := by
  have hk' : 0 < k := by omega
  have hd : (k^2)^2 ≤ b := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hk' (by decide : 2*2 ≤ 12)).trans hb
  obtain ⟨G,hm⟩ := graphs (by positivity) hd hn C
  haveI : Nonempty C := Fintype.card_pos_iff.mp (by rw [hc]; positivity)
  have hb' : 0 < b := (by positivity : 0 < k^12).trans_le hb
  obtain ⟨A,h₁,h₂⟩ := Port.exists_table M (by positivity) (Port.flexible hk hb hupp hc)
  refine ⟨fun n => Port.assign (G n) A, fun n hp he => ?_⟩
  exact ⟨hm n hp he,Port.sends (G n) A h₁,Port.detects (G n) A h₂,
    Port.sends (G n).rev A h₁,Port.detects (G n).rev A h₂⟩

end UnitaryQFT.Product.Cyclic.Sample
