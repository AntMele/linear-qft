import HexagonV2.Factorial.Description

/-!
# The endpoint records and their sort keys

The key is the concatenation of the group number and rank. Sorting
these keys orders every group's live rows by rank.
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

abbrev Source (p H : ℕ) := Meta p × Draws p H
abbrev Payload (p : ℕ) := (Word p × Word p) × Ends p

def indexKey (v : Payload p) := joinWord v.1.1 v.1.2

def packet (hH : 0 < H) (x : Source p H) : Cell (Payload p) :=
  (multiple H x.1, (x.1.2.1, x.1.2.2.2.2), ends hH (x.1.2.2, x.2))

def packets (hH : 0 < H) (x : Batch n p H) : Table (Payload p) n :=
  fun i => packet hH (x.1 i,x.2 i)

def fields (hH : 0 < H) (j J : Counts g p) (z : Fin n → Draws p H)
    (t : Fin n) (r : Word p) (i : Fin g) : Cell (Payload p) :=
  (true, (i.val,r), ends hH (row j J i r (z t)))

theorem packets_same (hH : 0 < H) (x : Fin n → Meta p) (z z' : Fin n → Draws p H) :
    Same (packets hH (x,z)) (packets hH (x,z')) := fun _ => rfl

theorem packets_count (hc : Requested d addr) (hs : Sized H j J d) (hH : 0 < H)
    (z : Fin n → Draws p H) :
    population (packets hH (describe j J addr,z)) ≤ 2*(total j + total J)/H :=
  (multiple_count hc j J H).trans_le (hs.total_le hH)

def sortedKey (y : Table (Payload p) n) := countKey (markedKey indexKey) y

variable {hH : 0 < H} {z : Fin n → Draws p H} {t v : Fin n} {i l : Fin g}
  {R S : Word p} {y : Table (Payload p) n} {e : Equiv.Perm (Fin n)}

theorem packet_of_addr (ht : addr t = some (R,i)) (hb : H < max (j i).val (J i).val) :
    trim (packets hH (describe j J addr,z)) t = fields hH j J z t R i := by
  have he := (multiple_eq j J ht).mpr hb
  simp only [trim, packets, packet, keep, he, if_true]
  simp [describe, ht, fields, row]

theorem addr_of_live
    (hy : ∀ t, y t = trim (packets hH (describe j J addr,z)) (e t))
    (ht : (y t).1 = true) :
    ∃ (R : Word p) (i : Fin g), addr (e t) = some (R,i) ∧
      y t = fields hH j J z (e t) R i := by
  rw [hy] at ht
  change multiple H (describe j J addr (e t)) = true at ht
  cases h : addr (e t) with
  | none => simp [multiple, describe, h] at ht
  | some x =>
    obtain ⟨R,i⟩ := x
    exact ⟨R, i, rfl, (hy t).trans (packet_of_addr h ((multiple_eq j J h).mp ht))⟩

theorem fields_key (hg : g ≤ 2^p) (ht : y t = fields hH j J z (e t) R i) :
    sortedKey y t = i.val * 2^p + R.val := by
  rw [sortedKey, countKey, ht, marked_value _ _ (by rfl)]
  simp [indexKey, fields, group_val hg]

theorem keys_unique (hg : g ≤ 2^p) (hc : Requested d addr)
    (hy : ∀ t, y t = trim (packets hH (describe j J addr,z)) (e t))
    (ht : (y t).1 = true) (he : sortedKey y v = sortedKey y t) : v = t := by
  have hv : (y v).1 = true := by
    by_contra hv
    have hh := last_blank indexKey (y t) (y v) ht (Bool.eq_false_iff.mpr hv)
    exact (ne_of_lt hh) he.symm
  obtain ⟨R,i,hi,hu⟩ := addr_of_live hy ht
  obtain ⟨S,l,hl,hw⟩ := addr_of_live hy hv
  rw [fields_key hg hu, fields_key hg hw] at he
  have hval : l.val = i.val := by
    have hr := ZMod.val_lt R
    have hs := ZMod.val_lt S
    rcases lt_trichotomy l.val i.val with h|h|h
    · have h' := Nat.mul_le_mul_right (2^p) h
      rw [Nat.succ_mul] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_right (2^p) h
      rw [Nat.succ_mul] at h'
      omega
  obtain rfl := Fin.ext hval
  obtain rfl := ZMod.val_injective _ (Nat.add_left_cancel he)
  exact e.injective (unique_label hc hl hi)

end HexagonV2.Factorial
