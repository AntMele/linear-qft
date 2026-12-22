import HexagonV2.Factorial.Row
import HexagonV2.Transport.Labels

/-!
# The location of every draw

A requested rank occurs exactly once. Dividing the desired position by
the number of slots identifies that rank, and the remainder identifies
the slot. The resulting map can omit padding slots but never uses a
slot twice.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open HexagonV2.Transport
variable {H : ℕ} {u d j J : Counts g p} {addr : Labels g n p}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

theorem unique_label (hc : Requested d addr) {t v : Fin n} {i : Fin g} {r : Word p}
    (ht : addr t = some (r,i)) (hv : addr v = some (r,i)) : t = v := by
  let s := univ.filter fun q => addr q = some (r,i)
  have he : s.card ≤ 1 := by rw [show s.card = _ from hc.count r i]; split <;> omega
  exact card_le_one.mp he _ (mem_filter.mpr ⟨mem_univ _, ht⟩) _
    (mem_filter.mpr ⟨mem_univ _, hv⟩)

theorem index_eq {r s : Word p} {a b : Fin H}
    (he : r.val*H + a.val = s.val*H + b.val) : r = s ∧ a = b := by
  have hr : r.val = s.val := by
    rcases lt_trichotomy r.val s.val with h|h|h
    · have h' := Nat.mul_le_mul_right H h
      rw [Nat.succ_mul] at h'
      omega
    · exact h
    · have h' := Nat.mul_le_mul_right H h
      rw [Nat.succ_mul] at h'
      omega
  rw [hr] at he
  exact ⟨ZMod.val_injective _ hr, Fin.ext (by omega)⟩

theorem next_index {r s : Word p} {a b : Fin H}
    (he : r.val*H + a.val + 1 = s.val*H + b.val) :
    (r = s ∧ a.val + 1 = b.val) ∨ (r.val + 1 = s.val ∧ a.val + 1 = H ∧ b.val = 0) := by
  rcases lt_trichotomy r.val s.val with h|h|h
  · have hs := Nat.mul_le_mul_right H h
    rw [Nat.succ_mul] at hs
    right
    have hu : s.val ≤ r.val + 1 := by
      by_contra! h'
      have ht := Nat.mul_le_mul_right H h'
      rw [Nat.succ_mul, Nat.succ_mul] at ht
      omega
    omega
  · rw [h] at he
    exact .inl ⟨ZMod.val_injective _ h, by omega⟩
  · have hs := Nat.mul_le_mul_right H h
    rw [Nat.succ_mul] at hs
    omega

/-- A position in one of the groups determines one physical slot. -/
structure Coverage (H : ℕ) (u : Counts g p) (addr : Labels g n p) where
  read : ∀ i, Fin (u i).val → Fin n × Fin H
  sound : ∀ i a, ∃ r : Word p, addr (read i a).1 = some (r,i) ∧
    r.val*H + (read i a).2.val = a.val
  unique : ∀ i (a : Fin (u i).val) (r : Word p) t (v : Fin H), addr t = some (r,i) →
    r.val*H + v.val = a.val → read i a = (t,v)

theorem coverage (hc : Requested d addr) (hH : 0 < H)
    (hu : ∀ i, (u i).val ≤ (d i).val * H) : Nonempty (Coverage H u addr) := by
  have h (i : Fin g) (a : Fin (u i).val) : ∃ t : Fin n × Fin H, ∃ r : Word p,
      addr t.1 = some (r,i) ∧ r.val*H + t.2.val = a.val := by
    let r : Word p := ↑(a.val / H)
    have hr : a.val/H < (d i).val := (Nat.div_lt_iff_lt_mul hH).mpr (a.isLt.trans_le (hu i))
    have hv : r.val = a.val / H := ZMod.val_natCast_of_lt (hr.trans (ZMod.val_lt (d i)))
    have hh := hc.count r i
    rw [if_pos (hv.symm ▸ hr)] at hh
    obtain ⟨t, ht⟩ := card_pos.mp (hh.symm ▸ Nat.zero_lt_one)
    refine ⟨(t, ⟨a.val%H, Nat.mod_lt _ hH⟩), r, (mem_filter.mp ht).2, ?_⟩
    rw [hv, mul_comm]
    exact Nat.div_add_mod _ _
  choose f hf using h
  refine ⟨⟨f, hf, ?_⟩⟩
  intro i a r t v ht hv
  obtain ⟨s, hs, he⟩ := hf i a
  obtain ⟨rfl, hi⟩ := index_eq (he.trans hv.symm)
  exact Prod.ext (unique_label hc hs ht) hi

/-- An independent physical key or draw may be used for at most one position. -/
def Coverage.embedding (C : Coverage H u addr) :
    (Σ i : Fin g, Fin (u i).val) ↪ Fin n × Fin H where
  toFun x := C.read x.1 x.2
  inj' := by
    rintro ⟨i,a⟩ ⟨l,b⟩ he
    change C.read i a = C.read l b at he
    obtain ⟨r, hr, ha⟩ := C.sound i a
    obtain ⟨s, hs, hb⟩ := C.sound l b
    rw [he] at hr ha
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hs))
    rw [Fin.ext (ha.symm.trans hb)]

end HexagonV2.Factorial
