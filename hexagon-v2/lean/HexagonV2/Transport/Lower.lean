import HexagonV2.Transport.Clean

/-!
# Halving multiplicities

An input has a child precisely if it requests at least two copies.
The record sent to that child carries the shifted multiplicity. We
pull the output labels of the smaller problem back through this map.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open Replicate (pairs pairs_val)

def paired (x : Counts m p) : Marks m := fun i => decide (2 ≤ (x i).val)

def pairsOf (x : Counts m p) : Counts m p := fun i => pairs (x i)

theorem live_le (x : Counts m p) : (support (live x)).card ≤ total x := by
  rw [show (support (live x)).card = ∑ i, if live x i then 1 else (0:ℕ) by simp [support]]
  refine sum_le_sum fun i _ => ?_
  simp only [live,decide_eq_true_eq]
  split <;> omega

theorem paired_live (x : Counts m p) : live (pairsOf x) = paired x := by
  funext i
  simp only [live,pairsOf,paired,pairs_val]
  apply Bool.eq_iff_iff.mpr
  simp
  omega

theorem total_half (x : Counts m p) : 2*total (pairsOf x) ≤ total x := by
  rw [total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pairsOf,pairs_val]
  omega

theorem paired_le {x : Counts m p} (h : total x ≤ 2^(k+1)) :
    (support (paired x)).card ≤ 2^k := by
  rw [← paired_live]
  have hv := total_half x
  rw [pow_succ] at h
  exact (live_le _).trans (by omega)

def lower (x : Counts m p) (sel : Fin n → Option (Fin m)) : Counts n p :=
  (rows sel (pairsOf x)).2

theorem lower_total {x : Counts m p} {sel : Fin n → Option (Fin m)}
    (hs : Packed (paired x) sel) : total (lower x sel) = total (pairsOf x) := by
  let f (i : Fin m) := (pairsOf x i).val
  trans ∑ j, ((sel j).map f).getD 0
  · refine sum_congr rfl fun j _ => ?_
    cases e : sel j <;> simp [e,lower,rows,f]
  rw [hs f]
  refine sum_congr rfl fun i _ => ?_
  rw [← paired_live]
  simp only [f,live,decide_eq_true_eq]
  split <;> omega

omit [Fintype A] [DecidableEq A] in
theorem lower_blank {x : Counts m p} {sel : Fin n → Option (Fin m)}
    (hs : Packed (paired x) sel) (y : Fin m → A) :
    Blank (live (lower x sel)) (rows sel y).2 := by
  intro j hj
  cases e : sel j with
  | none => simp [rows,e]
  | some i =>
    have hi := hs.source e
    rw [← paired_live] at hi
    have ee : live (lower x sel) j = live (pairsOf x) i := by simp [live,lower,rows,e]
    rw [ee,hi] at hj
    contradiction

theorem Requested.alive {x : Counts m p} {v : Labels m n p}
    (h : Requested x v) {j : Fin n} {z : Word p × Fin m} (e : v j = some z) :
    z.1.val < (x z.2).val := by
  have hp : 0 < (univ.filter fun t => v t = some (z.1,z.2)).card :=
    card_pos.mpr ⟨j,by simp [e]⟩
  rw [h.count z.1 z.2] at hp
  split at hp <;> omega

def pullLabels (sel : Fin n → Option (Fin m)) (v : Labels n l p) : Labels m l p :=
  fun j => (v j).bind fun z => (sel z.2).map fun i => (z.1,i)

omit [Fintype A] [DecidableEq A] in
theorem pull_ranked {x : Counts m p} {sel : Fin n → Option (Fin m)} {v : Labels n l p}
    (h : Requested (lower x sel) v) (y : Fin m → A) :
    ranked v (rows sel y).2 = ranked (pullLabels sel v) y := by
  apply Prod.ext <;> funext j <;> cases e : v j with
  | none => simp [ranked,rows,pullLabels,e]
  | some z =>
    have hz := h.alive e
    cases t : sel z.2 with
    | none => simp [lower,rows,t] at hz
    | some i => simp [ranked,rows,pullLabels,e,t]

theorem pull_requested {x : Counts m p} {sel : Fin n → Option (Fin m)} {v : Labels n l p}
    (hs : Packed (paired x) sel) (h : Requested (lower x sel) v) :
    Requested (pairsOf x) (pullLabels sel v) := by
  intro T _ f
  let g (z : Word p × Fin n) := ((sel z.2).map fun i => f (z.1,i)).getD 0
  let F (i : Fin m) := ∑ r ∈ range (pairsOf x i).val, f (r,i)
  trans ∑ j, ((v j).map g).getD 0
  · refine sum_congr rfl fun j _ => ?_
    cases e : v j with
    | none => simp [pullLabels,e]
    | some z => cases t : sel z.2 <;> simp [pullLabels,e,t,g]
  rw [h g]
  trans ∑ i, ((sel i).map F).getD 0
  · refine sum_congr rfl fun i _ => ?_
    cases t : sel i <;> simp [g,F,t,lower,rows]
  rw [hs F,← paired_live]
  refine sum_congr rfl fun i _ => ?_
  by_cases hh : 1 ≤ (pairsOf x i).val
  · simp [live,hh,F]
  · have h₀ : (pairsOf x i).val = 0 := by omega
    simp [live,h₀]

end HexagonV2.Transport
