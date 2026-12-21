import UnitaryQFT.Decoder.VoteExample

/-! A direct implementation of every voting round. We use a full
length-L error register in each round. The resulting group decoder
has a gate bound of O(L(1+t)), with no promise on its input. -/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT LinearQFT.Circuit Finset Encoding Subword
open scoped symmDiff Classical

variable {I : Type} [Fintype I] [DecidableEq I] {t k : ℕ}

namespace Partitions
variable (P : Partitions I)

def direct (s : Color → I → Bool) (x : I → Bool) : ℕ → I → Bool
  | 0 => x
  | u+1 => P.update (u+1) s (direct s x u)

def run (t : ℕ) (Z : Finset P.Side) (Y : Finset I) : Finset I :=
  support (P.direct (P.exampleBits (indicator Z)) (indicator Y) t)

theorem direct_eq (D : P.Refinement) (X E : Finset I) (t : ℕ) :
    P.run t (P.sideChecks X) (X ∆ E) = X ∆ P.residual E t := by
  unfold run
  induction t with
  | zero => rw [direct,support_indicator,residual]
  | succ u ih =>
    have hh := congrArg indicator ih
    rw [indicator_support] at hh
    rw [direct,hh,P.update_eq (P.example_eq D X u),residual]

theorem direct_cost (hb : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun z : (Color → I → Bool) × (I → Bool) => P.direct z.1 z.2 t)
      (t*(10000*Fintype.card I)) := by
  induction t with
  | zero =>
    rw [zero_mul]
    exact Computes.proj (Projection.snd (A:= Color → I → Bool) (B:=I → Bool))
  | succ u ih =>
    rw [Nat.succ_mul]
    have hc := (Computes.proj (Projection.fst (A:= Color → I → Bool) (B:=I → Bool))).pair (ih (fun v hv => hb v (by omega)))
    rw [Nat.zero_add] at hc
    exact hc.seq (P.update_cost (hb _ le_rfl))

theorem run_cost (hb : ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun x : (P.Side → Bool) × (I → Bool) =>
        indicator (P.run t (support x.1) (support x.2)))
      ((2700000+10000*t)*Fintype.card I) := by
  simp only [run,indicator_support]
  have hc := (P.example_cost.pre (Projection.fst (B:=I → Bool))).pair (Computes.proj Projection.snd)
  exact (hc.seq (P.direct_cost hb)).mono (by ring_nf; omega)

def directChecks (D : P.Refinement) {m : Mate I} (sep : P.Separated m t)
    (hk : 0 < k) (hkt : k ≤ 2^(2^t)) : Checks k I P.Side where
  enc := P.sideChecks
  dec := P.run t
  linear := P.side_add
  failure Q hQ := by
    refine (Law.prob_mono _ ?_).trans (P.decode_failure sep Q hQ hk hkt)
    rintro e ⟨X,hX⟩
    exact ⟨X, by rw [P.direct_eq D] at hX; rw [P.decode_eq]; exact hX⟩

end Partitions

theorem direct_checks (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      ∃ H : Checks k I R, Computes (fun x => indicator (H.enc (support x)))
        (405 * Fintype.card I) ∧ H.cost (2700000+10000*t) := by
  letI : Fintype Decoder.ColorField := Fintype.ofFinite _
  obtain ⟨P,m,⟨D⟩,sep,hb⟩ := concrete t
  let R := Location × P.Rows
  refine ⟨Position t,R,_,_,_,_,
    position_count _,?_,P.directChecks D sep hk hkt,?_,P.run_cost hb⟩
  · have hc : Fintype.card Location = 9 := by simp [Location]
    rw [Fintype.card_prod,hc]
    exact P.row_count (hb 1 ht)
  · unfold indicator
    simp only [Partitions.directChecks,Partitions.sideChecks,places,
      mem_filter,mem_univ,true_and]
    exact P.compute_compact (hb 1 ht)

end UnitaryQFT.Voting
