import UnitaryQFT.Decoder.VotePasses
import UnitaryQFT.Encoding.ReadoutCode

/-! Reduction from the sparse circuit cost to the two local passes.
The decoder first XORs the checks of the received word with the given
checks. Reconstructing the error suffices for every message at once. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions.Passes
open LinearQFT LinearQFT.Circuit Finset Encoding Subword
open Readout.Lift
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ} {P : Partitions I} (F : P.Passes t)

def correct (r : Finset P.Side) (Y : Finset I) : Finset I :=
  Y ∆ support (F.decoder (indicator (r ∆ P.sideChecks Y)))

theorem correct_eq {E : Finset I} (h : P.bad E t = ∅) (X : Finset I) :
    F.correct (P.sideChecks X) (X ∆ E) = X := by
  rw [correct,← P.side_add]
  have he : X ∆ (X ∆ E) = E := by simp
  rw [he,F.decoder_eq h,support_indicator]
  simp

def protectedChecks {m : Mate I} (sep : P.Separated m t)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) : Checks k I P.Side where
  enc := P.sideChecks
  dec := F.correct
  linear := P.side_add
  failure Q hQ := by
    apply group_failure (moves:=P.moves) (fun u i => P.moves_le _ i) Q hQ hk ht
    rintro e ⟨X,hX⟩
    have hne : P.bad (support e) t ≠ ∅ :=
      fun h => hX (F.correct_eq h X)
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
    obtain ⟨S,hS,hc,he,_⟩ := P.bad_tree m sep le_rfl hi
      (F:=∅) (by simp)
    exact ⟨i,S,hS,hc,fun j hj => (mem_filter.mp (he hj)).2⟩

theorem sparse {m : Mate I} (sep : P.Separated m t)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) (h : ∀ c i, (P.bucket 1 c i).card = 256) :
    SparseChecks (F.protectedChecks sep hk ht) := by
  refine ⟨?_,Readout.Lift.checks P,checks_binary P,check_binary_map P,check_wires P h⟩
  unfold indicator
  simp only [protectedChecks,sideChecks,places,mem_filter,mem_univ,true_and]
  exact P.compute_compact h

private theorem combine (J : Type) [Fintype J] [DecidableEq J] :
    Computes (fun x : (J → Bool) × (J → Bool) =>
      indicator (support x.1 ∆ support x.2)) (Fintype.card J * 5) := by
  apply Computes.assemble
  intro i
  have ha : Projection (fun x : (J → Bool) × (J → Bool) => x.1 i) :=
    fun p => .inr ⟨Sum.inl (i,p),fun _ => rfl⟩
  have hb : Projection (fun x : (J → Bool) × (J → Bool) => x.2 i) :=
    fun p => .inr ⟨Sum.inr (i,p),fun _ => rfl⟩
  convert Sparse.bit_xor (Computes.proj ha) (Computes.proj hb) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [indicator,decide_eq_true_eq,mem_symmDiff,support,mem_filter,mem_univ,true_and]
  cases x.1 i <;> cases x.2 i <;> decide

theorem checks_cost {m : Mate I} (sep : P.Separated m t)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) (h : ∀ c i, (P.bucket 1 c i).card = 256)
    {b : ℕ} (hb : ∑ i ∈ Icc 1 t, F.cost i ≤ b*Fintype.card I) :
    (F.protectedChecks sep hk ht).cost (b+415) := by
  let T := (P.Side → Bool) × (I → Bool)
  have hc : Computes (fun x : I → Bool => indicator (P.sideChecks (support x)))
      (405 * Fintype.card I) := (F.sparse sep hk ht h).1
  have ha : Projection (fun x : T => x.1) := Projection.fst
  have hd : Projection (fun x : T => x.2) := Projection.snd
  have hp := ((Computes.proj ha).pair (hc.pre hd)).seq (combine P.Side)
  have hr := ((Computes.proj hd).pair (hp.seq F.decoder_cost)).seq (combine I)
  have hw : Fintype.card P.Side ≤ Fintype.card I := by
    rw [Fintype.card_prod,show Fintype.card Location = 9 by simp [Location]]
    have := P.row_count h
    omega
  unfold Checks.cost
  convert hr.mono (show _ ≤ (b+415) * Fintype.card I by rw [add_mul]; omega) using 1
  funext x
  simp only [protectedChecks,correct,support_indicator]

/-- The gate count for the two local operations at scale i includes
all uses of that scale by the backward pass. -/
def LocalBound (a : ℕ) :=
  ∀ i ∈ Icc 1 t, F.cost i * 2^(8*(i/8)) ≤
    (a*Fintype.card I)*(1+i)*(1+8*i)^3

theorem total :
    ∃ C : ℕ, ∀ {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ}
        {P : Partitions I} (F : P.Passes t) {m : Mate I} (sep : P.Separated m t)
        (hk : 0 < k) (ht : k ≤ 2^(2^t)), (∀ c i, (P.bucket 1 c i).card = 256) →
        ∀ a, F.LocalBound a → (F.protectedChecks sep hk ht).cost (C*a+415) := by
  obtain ⟨C,hC⟩ := decoder_sum
  refine ⟨C,?_⟩
  intro I _ _ t k P F m sep hk ht h a ha
  apply F.checks_cost sep hk ht h
  rw [Nat.mul_assoc]
  exact hC _ _ _ ha

end UnitaryQFT.Voting.Partitions.Passes
