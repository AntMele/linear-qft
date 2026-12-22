import HexagonV2.Factorial.Contract

/-!
# How many rows enter the sort

Only groups that need a second row contribute. For those groups the
ceiling in the row count costs at most a factor of two.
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

theorem Sized.fit (hs : Sized H j J d) (hH : 0 < H) (i : Fin g) :
    max (j i).val (J i).val ≤ (d i).val * H := by
  let w := max (j i).val (J i).val
  have he := Nat.mod_add_div (w+H-1) H
  have hh := Nat.mod_lt (w+H-1) hH
  rw [hs i, mul_comm]
  change w ≤ H * ((w+H-1) / H)
  omega

theorem Sized.many (hs : Sized H j J d) (hH : 0 < H) (i : Fin g) (hd : 1 < (d i).val) :
    H < max (j i).val (J i).val := by
  rw [hs i] at hd
  have he := (Nat.le_div_iff_mul_le hH).mp hd
  omega

theorem Sized.total_le (hs : Sized H j J d) (hH : 0 < H) :
    (∑ i, if H < max (j i).val (J i).val then (d i).val else 0) ≤
      2*(total j + total J)/H := by
  rw [Nat.le_div_iff_mul_le hH, sum_mul, Transport.total, Transport.total, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  · rw [hs i]
    exact (Nat.div_mul_le_self _ _).trans (by omega)
  · simp

theorem rank_lt (hc : Requested d addr) {t : Fin n} {r : Word p} {i : Fin g}
    (ht : addr t = some (r,i)) : r.val < (d i).val := by
  have hp : 0 < (univ.filter fun q => addr q = some (r,i)).card :=
    card_pos.mpr ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  rw [hc.count] at hp
  split at hp <;> omega

theorem next_rank (hc : Requested d addr) {t : Fin n} {r : Word p} {i : Fin g}
    (ht : addr t = some (r,i)) : (r+1 : Word p).val = r.val + 1 := by
  have he : r.val+1 < 2^p := lt_of_le_of_lt (rank_lt hc ht : r.val+1 ≤ (d i).val)
    (ZMod.val_lt (d i))
  rw [← ZMod.val_natCast_of_lt he, Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]

theorem group_val (hg : g ≤ 2^p) (i : Fin g) : (i.val:Word p).val = i.val :=
  ZMod.val_natCast_of_lt (i.isLt.trans_le hg)

theorem group_eq (hg : g ≤ 2^p) {i l : Fin g} (he : (i.val:Word p) = (l.val:Word p)) : i = l :=
  Fin.ext (by rw [← group_val hg i, he, group_val hg l])

def multiple (H : ℕ) (x : Meta p) : Bool :=
  x.1 && (decide (H < x.2.2.1.val) || decide (H < x.2.2.2.1.val))

theorem multiple_eq (j J : Counts g p) {t : Fin n} {r : Word p} {i : Fin g}
    (ht : addr t = some (r,i)) :
    multiple H (describe j J addr t) = true ↔ H < max (j i).val (J i).val := by
  simp [multiple, describe, ht]

theorem multiple_count (hc : Requested d addr) (j J : Counts g p) (H : ℕ) :
    (∑ t, if multiple H (describe j J addr t) then 1 else 0) =
      ∑ i, if H < max (j i).val (J i).val then (d i).val else 0 := by
  let f (z : Word p × Fin g) := if H < max (j z.2).val (J z.2).val then 1 else 0
  trans ∑ t, ((addr t).map f).getD 0
  · refine sum_congr rfl fun t _ => ?_
    cases ht : addr t with
    | none => simp [multiple, describe, ht]
    | some x =>
      obtain ⟨r,i⟩ := x
      simp only [multiple_eq j J ht, Option.map_some, Option.getD_some, f]
  · rw [hc]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : H < max (j i).val (J i).val <;> simp only [f,h, if_true, if_false, sum_const, card_range, smul_eq_mul, mul_one, mul_zero]

end HexagonV2.Factorial
