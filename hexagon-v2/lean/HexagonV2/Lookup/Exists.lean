import HexagonV2.Lookup.SetupCost

/-!
# Instantiating the two sorts and ranked copies

One sorting key is the block header. The second concatenates the
header and copy rank. Both are projections onto distinct wires.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- Width sufficient for the two headers, ranks and row indices. -/
def span (s q d : ℕ) := s + (q+(q+1)+(d+1))

theorem shape_span (s q d : ℕ) : Shape q d (2^s*2^q) (span s q d) := by
  refine ⟨Nat.le_mul_of_pos_left _ (by positivity),?_,Nat.le_add_left _ _⟩
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold span; omega)

theorem span_bound (s q d : ℕ) : span s q d + 1 ≤ (s+3)*((q+d)+1) := by
  unfold span
  ring_nf
  omega

theorem header_sort (h : Sorting 10 c) (s q d : ℕ) :
    Nonempty (SimpleSort (Probe d) q (2^s*2^q) (span s q d) c) := by
  rw [← pow_add]
  apply h
  · unfold span; omega
  · simp only [Probe,width_prod,width_word,width_bool]
    unfold span; omega
  · unfold span; omega
  · exact (Pick.fst (Word q) (Probe d)).compute.mono
      (by rw [width_word]; unfold span; omega) (by omega)

theorem copy_sort (h : Sorting 10 c) (s q d : ℕ) :
    Nonempty (RankSort (Probe d) q (q+1) (2^s*2^q) (span s q d) c) := by
  rw [← pow_add]
  apply h
  · unfold span; omega
  · simp only [Probe,width_prod,width_word,width_bool]
    unfold span; omega
  · unfold span; omega
  · have he := ((Pick.fst (Word q × Word (q+1)) (Probe d)).compute.input
      (Wiring.assoc _ _ _).symm).output (Wiring.join _ _)
    exact he.mono (by simp only [width_prod,width_word]; unfold span; omega) (by omega)

theorem setups (F : Transport.Family s b) :
    ∃ a c : ℕ, ∀ q d : ℕ, Nonempty (Setup q d (2^s*2^q) (span s q d) a b c) := by
  obtain ⟨a,ha⟩ := guesses
  obtain ⟨c,hc⟩ := sorting 10
  refine ⟨a,c,fun q d => ?_⟩
  obtain ⟨g⟩ := ha (Word (q+1)) (Nat.le_succ q) (width_word _).le
  obtain ⟨r⟩ := header_sort hc s q d
  obtain ⟨t⟩ := copy_sort hc s q d
  exact ⟨⟨⟨g,F.replicate _ _ _ le_rfl⟩,⟨r,t⟩⟩⟩

end HexagonV2.Lookup
