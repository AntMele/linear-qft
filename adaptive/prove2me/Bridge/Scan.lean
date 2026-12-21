import Bridge.MeasureBit

/-! Read a register one bit at a time, with the basis chosen from earlier outcomes. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit QAlgorithms
open scoped Classical

variable {w : ℕ} {D I : Type} [Reg I]

/-- The remaining positions are in s. The bits outside s have already been read. -/
private def agrees (s : Finset (Pos I)) (u t : I) : Prop :=
  ∀ j, j ∉ s → atBit t j = atBit u j

private def record (u : I) (i : Pos I) (b : Bool) : I :=
  Reg.enc.symm (Function.update (Reg.enc u) i b)

private theorem agrees_erase {s : Finset (Pos I)} {i : Pos I} (hi : i ∈ s)
    (u t : I) (b : Bool) :
    agrees (s.erase i) (record u i b) t ↔ agrees s u t ∧ atBit t i = b := by
  have he (j : Pos I) : atBit (record u i b) j = Function.update (Reg.enc u) i b j := by
    simp [atBit, record]
  constructor
  · intro h
    refine ⟨fun j hj => ?_, by simpa [he] using h i (by simp)⟩
    have hji : j ≠ i := fun e => hj (e ▸ hi)
    exact (h j (by simp [hj])).trans ((he j).trans (Function.update_of_ne hji _ _))
  · rintro ⟨h, hb⟩ j hj
    rw [he]
    by_cases hji : j = i
    · simp [hji, hb]
    · rw [Function.update_of_ne hji]
      exact h j (fun hj' => hj (Finset.mem_erase.mpr ⟨hji, hj'⟩))

variable [Fintype I]

/-- Starting with the partial record u, run the continuation for each compatible
outcome t with the product of the amplitudes of the remaining measurements. -/
private theorem scan_aux (x : Place w I) (time : Pos I → ℕ) (U : I → Pos I → Sq Bool)
    (hu : ∀ t i, IsIso (U t i))
    (hc : ∀ t s i, (∀ j, time j < time i → atBit t j = atBit s j) → U t i = U s i)
    (z : D → Qubits w) (hz : ∀ d j, z d (x j) = false)
    (k : ℕ) (A : I → AC w) (hA : ∀ t, (A t).maxGates ≤ k)
    (s : Finset (Pos I)) (u : I) (p : D → Qubits w) (a : D → ℂ)
    (hp : ∀ d q, (∀ j ∈ s, x j ≠ q) → p d q = z d q) :
    ∃ B : AC w, B.maxGates ≤ 2 * s.card + k ∧ ∀ f,
      score B (weighted p a) f = ∑ t : I, if agrees s u t then
        score (A t) (weighted z (fun d => a d * ∏ j ∈ s, U t j (atBit t j) (p d (x j)))) f
        else 0 := by
  induction s using Finset.strongInductionOn generalizing u p a with
  | _ s ih =>
    by_cases hs : s = ∅
    · subst s
      have he : p = z := funext fun d => funext fun q => hp d q (by simp)
      have ha (t : I) : agrees ∅ u t ↔ t = u :=
        ⟨fun h => bit_ext (fun j => h j (by simp)), by rintro rfl; exact fun _ _ => rfl⟩
      refine ⟨A u, by simpa using hA u, fun f => ?_⟩
      simp [ha, he]
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s time (Finset.nonempty_iff_ne_empty.mpr hs)
    let p' := fun d => Function.update (p d) (x i) false
    let a' := fun b d => a d * U u i b (p d (x i))
    have hp' : ∀ d q, (∀ j ∈ s.erase i, x j ≠ q) → p' d q = z d q := by
      intro d q hq
      by_cases hqi : q = x i
      · simp [hqi, p', hz]
      rw [show p' d q = p d q from Function.update_of_ne hqi _ _]
      apply hp
      intro j hj h
      exact hq j (Finset.mem_erase.mpr ⟨fun e => hqi (h.symm.trans (congrArg x e)),hj⟩) h
    choose B hB hf using fun b =>
      ih (s.erase i) (Finset.erase_ssubset hi) (record u i b) p' (a' b) hp'
    obtain ⟨C, hC, hstep⟩ := measure_bit (x i) (U u i) (hu u i) p a _ B hB
    refine ⟨C, by have := Finset.card_erase_add_one hi; omega, fun f => ?_⟩
    rw [hstep]
    change (∑ b, score (B b) (weighted p' (a' b)) f) = _
    simp only [hf, agrees_erase hi]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : agrees s u t
    · have hU : U u i = U t i :=
        hc u t i fun j hj => (ht j (fun h => (hmin j h).not_gt hj)).symm
      rw [Finset.sum_eq_single (atBit t i)]
      · rw [if_pos ⟨ht,rfl⟩, if_pos ht]
        congr 2
        funext d
        dsimp only [a']
        rw [hU, mul_assoc, ← Finset.mul_prod_erase s _ hi]
        congr 2
        apply Finset.prod_congr rfl
        intro j hj
        rw [show p' d (x j) = p d (x j) from
          Function.update_of_ne (x.injective.ne (Finset.mem_erase.mp hj).1) _ _]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · simp [ht]

theorem scan (x : Place w I) (time : Pos I → ℕ) (U : I → Pos I → Sq Bool)
    (hu : ∀ t i, IsIso (U t i))
    (hc : ∀ t s i, (∀ j, time j < time i → atBit t j = atBit s j) → U t i = U s i)
    (p z : D → Qubits w) (hz : ∀ d j, z d (x j) = false)
    (ho : ∀ d q, q ∉ Set.range x → z d q = p d q) :
    Runs (col p) (fun t : I => weighted z (fun d => ∏ i, U t i (atBit t i) (p d (x i))))
      (2 * width I) := by
  intro k A hA
  have hp (d : D) (q : Fin w) (h : ∀ j ∈ Finset.univ, x j ≠ q) : p d q = z d q :=
    (ho d q (fun ⟨j,hj⟩ => h j (Finset.mem_univ j) hj)).symm
  obtain ⟨B,hB,hf⟩ := scan_aux x time U hu hc z hz k A hA Finset.univ (zeros I) p
    (fun _ => 1) hp
  refine ⟨B, by simpa [width] using hB, fun f => ?_⟩
  simpa [agrees, weighted, col] using hf f

end LinearQFT.Bridge
