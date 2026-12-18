import LinearQFT.Circuit.Execution
import LinearQFT.Factory.Preparation

/-!
Finite costs for Lemma IV.1 and the adaptive QFT in Theorem I.1. The
circuit in these bounds is definitionally the same one as in the
diamond-norm theorem. Gate and live-space bounds hold simultaneously.
-/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Slot Resource Matrix

variable {p Q P n b L : ℕ}

theorem store_wiring (p : ℕ) (i : Fin Q) : Wiring (swapOutput p i) := by
  rintro (⟨j,r⟩|r)
  · by_cases h : j = i
    · subst j
      refine ⟨Sum.inr r, ?_⟩
      intro z
      change atBit (Function.update z.1 i z.2 i) r = atBit z.2 r
      rw [Function.update_self]
    · refine ⟨Sum.inl (j,r), ?_⟩
      intro z
      change atBit (Function.update z.1 i z.2 j) r = atBit (z.1 j) r
      rw [Function.update_of_ne h]
  · exact ⟨Sum.inl (i,r),fun _ => rfl⟩

theorem outputs_fit (p Q P : ℕ) : AllFit P (outputs p Q) := by
  intro s hs
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hs
  exact ((Program.layout (P := P) (store_wiring p i)).seq
    (Program.discard _ _)).mono (by rw [pair_width]; omega)
      (by rw [width_prod,pair_width]; omega) le_rfl

theorem preparation_program (S : Setup) (Q : ℕ) (ε : ℝ) (hp : 0 < p) :
    Program (max 3 (p+1)) (S.execute ε (outputs p Q))
      (factoryGates S.band S.family.d Q (S.batch p Q ε) p)
      (Q*(2*p)+peak (S.batch p Q ε) p) (randomBits Q (S.batch p Q ε) p) := by
  have hc := execute_program S ε (le_max_left 3 (p+1)) (le_max_right _ _) hp
    (outputs_fit p Q _)
  rw [outputs_length, wires_width] at hc
  exact hc

/-- All the parameters used by the block circuit. -/
def batchSize (S : Setup) (b L : ℕ) (ε : ℝ) :=
  S.batch (2*b) (Blocks.copies L) (ε/4)

def operations (S : Setup) (n b L : ℕ) (ε : ℝ) :=
  factoryGates S.band S.family.d (Blocks.copies L) (batchSize S b L ε) (2*b) + 3*n

def workspace (S : Setup) (b L : ℕ) (ε : ℝ) :=
  peak (batchSize S b L ε) (2*b)

def randomness (S : Setup) (b L : ℕ) (ε : ℝ) :=
  randomBits (Blocks.copies L) (batchSize S b L ε) (2*b)

theorem adaptive_program (s : Blocks.Layout b n L) (S : Setup) (ε : ℝ) :
    Program (2*b+1) (s.adaptive S ε) (operations S n b L ε) (n+workspace S b L ε)
      (randomness S b L ε) := by
  have hb := s.dimensions.2.2.1
  have he := execute_program S (ε/4) (by omega : 3 ≤ 2*b+1) (le_refl _)
    (by omega : 0 < 2*b) (AllFit.schedule s (by omega) (by omega))
  rw [s.schedule_length,width_word] at he
  exact (he.seq (Program.coherent (output_cost s))).mono le_rfl
    (by unfold workspace batchSize; rw [width_word]; omega) le_rfl

def blocks (n b : ℕ) := ⌈(n:ℝ) / b⌉₊

/-- The factor 1/2 leaves room for the separate compilation step. -/
theorem finite_quantum (S : Setup) {ε : ℝ} (hn : 0 < n) (hε : 0 < ε) (h1 : ε ≤ 1) :
    let b := Blocks.width n (ε/8)
    let L := blocks n b
    let F := algorithm S n ε hn hε h1
    F.TP ∧ F.DiamondLE (fourierChannel n) (ε/2) ∧
      Program (2*b+1) F (operations S n b L ε) (n+workspace S b L ε) (randomness S b L ε) := by
  have he := finite_accuracy S hn hε h1
  refine ⟨he.1,he.2,?_⟩
  let s := (chosenLayout n ε hn hε h1).2
  have hc := adaptive_program s S ε
  have hl : (chosenLayout n ε hn hε h1).1 = blocks n (Blocks.width n (ε/8)) := s.count
  rw [← hl]
  exact hc

end LinearQFT.Circuit
