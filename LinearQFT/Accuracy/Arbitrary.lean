import LinearQFT.Accuracy.Cost

/-!
The discussion after Theorem I.1. The error need not be inverse polynomial
here. We count arbitrary single-qubit phase rotations as exact operations.
-/

noncomputable section
namespace LinearQFT.AccuracyBounds
open Factory Blocks Circuit Scaling

variable {l n : ℕ} {ε : ℝ}

def Attainable (n : ℕ) (ε : ℝ) (g a : ℕ) :=
  ∃ (F : Process (Word n) (Word n)) (P r : ℕ), F.TP ∧
    F.DiamondLE (fourierChannel n) ε ∧ Program P F g (n+a) r

theorem Attainable.mono {g a g' a' : ℕ} (h : Attainable n ε g a) (hg : g ≤ g') (ha : a ≤ a') :
    Attainable n ε g' a' := by
  obtain ⟨F,P,r,ht,he,hc⟩ := h
  exact ⟨F,P,r,ht,he,hc.mono hg (Nat.add_le_add_left ha _) le_rfl⟩

theorem by_length (S : Setup) (hn : 0 < n) (hε : 0 < ε) (h1 : ε ≤ 1) (hl : 0 < l)
    (h : n/ε ≤ (2:ℝ)^l) :
    Attainable n ε (gateConstant S*(n+l^3)) (spaceConstant S*l^2) := by
  obtain ⟨ht,he,hp⟩ := finite_quantum S hn hε h1
  let s := (chosenLayout n ε hn hε h1).2
  obtain ⟨hg,ha⟩ := sizes S hn hε hl h s
  rw [s.count] at hg ha
  exact ⟨_,_,_,ht,he.mono (half_le_self hε.le),
    hp.mono hg (Nat.add_le_add_left ha _) le_rfl⟩

theorem arbitrary_accuracy (S : Setup) (hn : 0 < n) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let l := length (n/ε)
    Attainable n ε (gateConstant S*(n+l^3)) (spaceConstant S*l^2) :=
  by_length S hn hε h1 (length_pos _) (pow_length _ (by positivity))

/-- No additive constant in the logarithm is needed for n ≥ 2. -/
theorem arbitrary_accuracy_real (S : Setup) (hn : 2 ≤ n) (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ g a : ℕ, Attainable n ε g a ∧
      (g : ℝ) ≤ (gateConstant S:ℝ) * (n + (2*Real.logb 2 (n/ε))^3) ∧
      (a : ℝ) ≤ (spaceConstant S:ℝ) * (2*Real.logb 2 (n/ε))^2 := by
  have hh : 2 ≤ (n:ℝ)/ε := by
    rw [le_div_iff₀ hε]
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith
  have hl := length_log hh
  refine ⟨_,_,arbitrary_accuracy S (by omega : 0 < n) hε h1,?_,?_⟩
  · push_cast
    gcongr
  · push_cast
    gcongr

end LinearQFT.AccuracyBounds
