import HexagonV2.Calibration.Window
import HexagonV2.Correction.Accuracy

/-!
# Deterministic cutoffs for the three amplification stages

For each scalar we give two options. The exact sign search returns precisely
the integer in the physical construction. A dyadic estimate with two extra
bits yields a possibly different cutoff with the same error bound.
-/

namespace HexagonV2.Calibration
open LinearQFT UnitaryQFT HexagonV2.Correction Finset

open UnitaryQFT.Preprocessing HexagonV2.Checks HexagonV2.Twice HexagonV2.Erase

variable {s n a p k q t g l : ℕ} {u : Rad n} {z η : ℝ}

/-- The values returned by the executable routines are compared to mathematical
scalars. In particular `exact_floor` rewrites a physical threshold to an
integer computed without any real arithmetic. -/
structure Certified (u : Rad n) (z : ℝ) : Prop where
  value : u.val = z
  range : z ∈ Set.Icc (1/2:ℝ) 1
  exact_floor : ∀ p : ℕ, cutoff p u = acceptance p z
  dyadic : ∀ p : ℕ, |(estimate p u:ℝ)-z| ≤ 1/(2:ℝ)^p
  nearest : ∀ p : ℕ, Valid p (threshold p (estimate (p+2) u)) z

theorem certify (hu : u.val = z) (hz : z ∈ Set.Icc (1/2:ℝ) 1) : Certified u z := by
  subst z
  exact ⟨rfl,hz,fun p => cutoff_eq p hz,
    fun p => estimate_error p ⟨by linarith [hz.1],hz.2⟩,fun p => estimate_valid p hz⟩

theorem twice (gs : List (Gate (s+a)))
    (hd : Near (wordUnit gs * init (Word s) (0 : Word a))
      (init (Word s) (0 : Word a) * qft s) η) (hm : 8*(k:ℝ)*η ≤ 1) :
    Certified (batch gs k) (meanProb 0 (wordUnit gs) ^ (2*k)) :=
  certify (batch_val gs k) (batch_lower (wordUnit_iso gs) hd hm)

theorem reader (gs : List (Gate (s+a)))
    (hd : Near (wordUnit gs * init (Word s) (0 : Word a))
      (init (Word s) (0 : Word a) * qft s) η) (hm : 8*η ≤ 1) :
    Certified (pbar gs) (avg (hit (copies Unit (wordUnit gs)) (fun _ => 0))) :=
  certify (pbar_reader gs) (average_hit_mem (wordUnit_iso gs) hd (by simpa using hm))

theorem perWord (gs : List (Gate (s+a)))
    (hd : Near (wordUnit gs * init (Word s) (0 : Word a))
      (init (Word s) (0 : Word a) * qft s) η) (hm : 8*η ≤ 1)
    (hp : 3 ≤ p) (hk : k ≤ 2^(p-1)) :
    Certified (boosted gs p k)
      (PerWord.gamma p (avg (hit (copies Unit (wordUnit gs)) (fun _ => 0))) ^ k) := by
  have hh := (reader gs hd hm).range
  apply certify _ (PerWord.gamma_power hp hh hk)
  rw [average_hit,Fintype.card_unit,pow_one] at hh ⊢
  exact boosted_val gs p k hh

theorem overlapFrame (ht : 96*l ≤ t) (hg : g ≤ 2^l) :
    Certified (frame (t*8) (t*7) g) (Overlap.scalar (2^(t*8)) g (2^(t*7))) :=
  certify (frame_val (by omega) g) (scalar_ok ht hg)

/-- The first cutoff in the batch can also be chosen with two guard bits.
When it changes, recompute the cubic coefficient with that integer. -/
def roundedBatch (gs : List (Gate (s+a))) (p k : ℕ) :=
  let v := pbar gs
  let b := threshold p (estimate (p+2) v)
  times (cubicAt p b v) k

theorem roundedBatch_correct (gs : List (Gate (s+a)))
    (hd : Near (wordUnit gs * init (Word s) (0 : Word a))
      (init (Word s) (0 : Word a) * qft s) η) (hm : 8*η ≤ 1)
    (hp : 3 ≤ p) (hk : k ≤ 2^(p-1)) :
    let b := threshold p (estimate (p+2) (pbar gs))
    let z := avg (hit (copies Unit (wordUnit gs)) (fun _ => 0))
    Valid p b z ∧ Certified (roundedBatch gs p k) (amplitude p b z ^ k) := by
  have h := reader gs hd hm
  have hb := h.nearest p
  refine ⟨hb,certify ?_ (hb.gain_power hp h.range hk)⟩
  rw [roundedBatch,times_val,cubicAt_val,h.value]

end HexagonV2.Calibration
