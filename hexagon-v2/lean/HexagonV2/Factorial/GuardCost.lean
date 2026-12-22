import HexagonV2.Factorial.PacketCost

/-!
# Testing consecutive endpoints in the sorted table

Checking the rank increment in the original word width is exact
because every requested rank is strictly below a representable count.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Transport HexagonV2.Physical HexagonV2.Marks
open HexagonV2.Arithmetic HexagonV2.Lookup
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort
variable {H h c b a r s t w k : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def pairBit (x : (Bool × Bool) × Bool × Bool × Bool) : Bool :=
  if x.1.1 = true ∧ x.1.2 = true ∧ x.2.1 = true ∧ x.2.2.1 = true then x.2.2.2 else true

private theorem next_cost (p : ℕ) :
    Cost (p+1) (p+1) 430 (fun x : Word p => x+1) := by
  apply Cost.of_comp (compute_move (Moves.atom (add_constant le_rfl (1:Word p))))
  · rw [width_word]; omega
  · omega

theorem guardPair_cost :
    ∃ c : ℕ, ∀ p : ℕ, Cost (p+1) (p+1) c (guardPair (p:=p)) := by
  obtain ⟨a,ha⟩ := Local.boolean pairBit
  obtain ⟨b,hb⟩ := link_cost
  obtain ⟨d,hd⟩ := threshold_cost
  refine ⟨a+b+12*d+2500,fun p => ?_⟩
  have hf : Cost (p+1) (p+1) 10 (fun z : Cell (Payload p) => z.1) :=
    Cost.of_comp (Pick.fst _ _).compute (by rw [width_bool]; omega) (by omega)
  have hg : Cost (p+1) (p+1) 10 (fun z : Cell (Payload p) => z.2.1.1) :=
    Cost.of_comp (((Pick.fst (Word p) (Word p)).compute.onFirst (Ends p)).onSecond Bool)
      (by rw [width_word]; omega) (by omega)
  have hr : Cost (p+1) (p+1) 10 (fun z : Cell (Payload p) => z.2.1.2) :=
    Cost.of_comp (((Pick.snd (Word p) (Word p)).compute.onFirst (Ends p)).onSecond Bool)
      (by rw [width_word]; omega) (by omega)
  have hl : Cost (p+1) (p+1) 120 (fun z : Cell (Payload p) => z.2.2) :=
    Cost.of_comp ((Pick.snd (Word p × Word p) (Ends p)).compute.onSecond Bool)
      (by simp only [Ends, Endpoint, width_prod, width_bool, width_word]; omega) (by omega)
  have he := Cost.eq (A:=Word p) (c:=1) (Scale.word p) hd (by rw [width_word]; omega)
  have h₀ := hf.tensor hf
  have h₁ := (hg.tensor hg).seq he
  have h₂ := ((hr.seq (next_cost p)).tensor hr).seq he
  have h₃ := (hl.tensor hl).seq (show Cost _ _ b (link (p:=p)) from hb p)
  have hh := (h₀.fork (h₁.fork (h₂.fork h₃))).seq (Cost.single (Scale.word p) ha)
  apply (hh.mono (by omega)).change
  intro z
  simp [pairBit, guardPair]

/-- The gate and depth costs of the local conjunction and the global conjunction. -/
theorem tests_cost :
    ∃ c : ℕ, ∀ {p k h : ℕ}, k ≤ 2*p → h ≤ p →
      Cost (2^k*(2^h*(p+1))) (p+1) c (testAll (n:=2^k) (p:=p) (H:=2^h)) ∧
      Cost (2^k*(p+1)) (p+1) c (testLinks (n:=2^k) (p:=p)) := by
  obtain ⟨a,ha⟩ := guardPair_cost
  obtain ⟨b,hb⟩ := testRow_cost
  obtain ⟨d,hd⟩ := threshold_cost
  refine ⟨a+b+2*d+520,fun {p k h} hk hh => ?_⟩
  have hn : 1 ≤ 2^k := Nat.one_le_two_pow
  have hH : 1 ≤ 2^h := Nat.one_le_two_pow
  have hh' := Nat.mul_le_mul_right (2^k) hH
  have hl : Nat.clog 2 (2^k) ≤ 2*p :=
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl).trans hk
  have hu := Nat.mul_le_mul_left d hl
  have hv := Nat.mul_le_mul_left d hn
  have hw := Nat.mul_le_mul_left d hh'
  constructor
  · have hs := (all_cost hd (Fin (2^k)) (hb hh).comp).input
      (split_layout _ (Meta p) (Draws p (2^h))).symm
    apply (Cost.of_comp hs ?_ ?_).change
    · intro x
      apply Bool.eq_iff_iff.mpr
      simp only [testAll, decide_eq_true_eq]
      rfl
    · rw [Fintype.card_fin]
      ring_nf at hh' hv hw ⊢
      omega
    · rw [Fintype.card_fin]
      ring_nf at hu ⊢
      omega
  · apply Cost.of_comp (adjacent_cost hd (ha p).comp (2^k))
    · simp only [Cell, Payload, Ends, Endpoint, width_prod, width_bool, width_word]
      ring_nf at hv ⊢
      omega
    · ring_nf at hu ⊢
      omega

end HexagonV2.Factorial
