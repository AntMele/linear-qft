import UnitaryQFT.Decoder.VoteTrees
import UnitaryQFT.Decoder.Failure

/-! Voting from the received word and correct bucket checks. Each
round uses parity and locator data at its own scale. This is a
functional specification and does not charge for accessing them. -/
noncomputable section
namespace UnitaryQFT.Voting.Partitions
open Finset
open scoped Classical symmDiff

variable {I : Type} [DecidableEq I] (P : Partitions I)

abbrev Check (u : ℕ) := ZMod 2 × (Fin (8*u) → ZMod 2)

def checks (D : Finset I) (u : ℕ) (c : Color) (i : I) : Check u :=
  ∑ j ∈ P.bucket u c i, if j ∈ D then (1,P.addr u c j) else 0

theorem checks_xor (X E : Finset I) (u : ℕ) (c : Color) (i : I) :
    P.checks (X ∆ E) u c i = P.checks X u c i + P.checks E u c i := by
  unfold checks
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hh : (P.addr u c j + P.addr u c j) = 0 := by
    funext a
    exact CharTwo.add_self_eq_zero _
  by_cases hx : j ∈ X <;> by_cases he : j ∈ E <;>
    simp [mem_symmDiff,hx,he,Prod.mk_add_mk,hh,CharTwo.add_self_eq_zero]
  rfl

theorem checks_report (D : Finset I) (u : ℕ) (c : Color) (i : I) :
    P.checks D u c i = (1,P.addr u c i) ↔ P.reports u D c i = (1,P.addr u c i) := by
  have hb : (P.bucket u c i).filter (· ∈ D) = D ∩ P.bucket u c i := by
    ext j
    simp [and_comm]
  unfold checks reports
  rw [← sum_filter,hb]
  have he (n : ℕ) : (n : ZMod 2) = 1 ↔ n%2 = 1 := by
    rw [← (ZMod.val_injective 2).eq_iff,ZMod.val_natCast]
    rfl
  rw [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum]
  simp [he]

variable [Fintype I]

def decode (C : (u : ℕ) → Color → I → Check u) (Y : Finset I) : ℕ → Finset I
  | 0 => Y
  | u+1 =>
    let D := decode C Y u
    D ∆ univ.filter (fun i => 5 ≤ (univ.filter fun c =>
      P.checks D (u+1) c i + C (u+1) c i = (1,P.addr (u+1) c i)).card)

/-- The residual error is independent of the transmitted word. -/
theorem decode_eq (X E : Finset I) (t : ℕ) :
    P.decode (P.checks X) (X ∆ E) t = X ∆ P.residual E t := by
  induction t with
  | zero => rfl
  | succ u ih =>
    rw [decode,ih,residual]
    rw [symmDiff_assoc]
    have h (D : Finset I) (c : Color) (i : I) :
        P.checks (X ∆ D) (u+1) c i + P.checks X (u+1) c i =
          P.checks D (u+1) c i := by
      rw [← checks_xor]
      simp [symmDiff_comm X D]
    simp only [votes,h,checks_report]

theorem failure_tree {mate : Mate I} {t : ℕ} (sep : P.Separated mate t)
    (X E : Finset I) (h : P.decode (P.checks X) (X ∆ E) t ≠ X) :
    ∃ i, ∃ S ∈ witnesses P.moves t i, S.card = 2^t ∧ S ⊆ E := by
  have hn : P.residual E t ≠ ∅ := by
    intro he
    exact h (by rw [decode_eq,he]; simp)
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hn
  exact ⟨i,P.residual_tree mate sep hi⟩

open LinearQFT Subword

/-- A single event ensures correct decoding for every message, even
one chosen after the independent flips have been sampled. -/
theorem decode_failure {mate : Mate I} {t k : ℕ} (sep : P.Separated mate t)
    (Q : I → Law Bool) (hp : ∀ i, (Q i).mass true ≤ 1/2^48)
    (hk : 0 < k) (ht : k ≤ 2^(2^t)) :
    (independent Q).prob (fun e => ∃ X : Finset I,
      P.decode (P.checks X) (X ∆ univ.filter (fun i => e i = true)) t ≠ X) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8 := by
  apply group_failure (moves:=P.moves) (fun u i => P.moves_le _ i) Q hp hk ht
  rintro e ⟨X,hX⟩
  obtain ⟨i,S,hS,hc,he⟩ := P.failure_tree sep X _ hX
  exact ⟨i,S,hS,hc,fun j hj => (mem_filter.mp (he hj)).2⟩

end UnitaryQFT.Voting.Partitions
