import LinearQFT.Uniform.Accuracy
import LinearQFT.Scaling.Optimal

/-!
A single schedule with integer parameters, including the identifiers
of both classical programs and their cost. The only remaining part of
the classical accounting here is the elementary instruction stream.
-/

noncomputable section
namespace LinearQFT.Uniform
open Blocks Factory Scaling Circuit DecodeRAM Filter

variable {n L d : ℕ} {ε : ℝ} (S : Setup) (E : Decoder.Explicit S.family)

def layout (d n : ℕ) (hn : 0 < n) := (partition _ _ (block_pos d hn) hn).2

def channel (d n : ℕ) (hn : 0 < n) := scheduled S (layout d n hn)

def requests (d n : ℕ) := copies (divide n (block d n))

def graphAndDecoderTime (d n : ℕ) :=
  E.factoryTime (requests d n) (2*block d n) (thresholdBits S d n)

theorem scheduled_scaling (s : Layout (block d n) n L)
    (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    Program ((factor S d+1)*bits n) (scheduled S s)
      (gateFactor S d*n) (n+spaceFactor S d*bits n^2) (coinFactor S d*n) := by
  have hs := integer_sizes S s
  have hc := scheduled_program S s
  have hg := hs.gates h2 h3 S.band S.family.d
  have ha := hs.live
  have hr := hs.coins h2
  have hP : 2*block d n + 1 ≤ (factor S d+1)*bits n := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add hs.width (bits_one _)
  exact (hc.precision hP).mono (by rw [gateFactor,add_mul]; exact Nat.add_le_add_right hg _)
    (Nat.add_le_add_left ha _) hr

theorem actual_decoder (d n : ℕ) :
    let C := code S d n
    let a := E.tables (thresholdBits S d n)
    E.find (thresholdBits S d n) = index S d n ∧
    Tables C.graph a ∧
    listing (batch S d n) S.family.d a = C.graph.interactions.map pairIndex ∧
    ∀ o : Checks (2*block d n) (rowCount S d n),
      compute a S.family.d S.family.D o = estimate C o :=
  ⟨E.find_correct _, E.tables_correct _, batch_agrees E _ _⟩

theorem graph_and_decoder (hn : 0 < n) (h2 : bits n ^ 2 ≤ n)
    (he : bits n ^ (E.polyDegree+1) ≤ n) :
    graphAndDecoderTime S E d n ≤ classicalFactor E (factor S d) * n * bits (bits n) := by
  have hs := integer_sizes S (layout d n hn)
  have hc : (partition _ _ (block_pos d hn) hn).1 = divide n (block d n) := partition_count _ _ _ _
  rw [hc] at hs
  exact decoding_time E hs h2 he

theorem integer_bounds (h : Accuracy n d ε) (hn : 0 < n)
    (h2 : bits n^2 ≤ n) (h3 : bits n^3 ≤ n) (he : bits n^(E.polyDegree+1) ≤ n) :
    (channel S d n hn).TP ∧
    (channel S d n hn).DiamondLE (fourierChannel n) (ε/2) ∧
    Program ((factor S d+1)*bits n) (channel S d n hn)
      (gateFactor S d*n) (n+spaceFactor S d*bits n^2) (coinFactor S d*n) ∧
    graphAndDecoderTime S E d n ≤ classicalFactor E (factor S d) * n * bits (bits n) :=
  ⟨scheduled_tp S _,scheduled_accuracy S h _,scheduled_scaling S _ h2 h3,
    graph_and_decoder S E hn h2 he⟩

end LinearQFT.Uniform
