import HexagonV2.Factorial.Packets

/-!
# Checking the bridge between two copies

Consecutive ranks in one group give consecutive integer keys. The two
keys occur exactly once and must therefore be adjacent in the sorted
table. No other comparison can reject a correct pair.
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

/-- Only records of the same group at the next rank have to agree. -/
def guardPair (z : Cell (Payload p) × Cell (Payload p)) : Bool :=
  if z.1.1 = true ∧ z.2.1 = true ∧ z.1.2.1.1 = z.2.2.1.1 ∧
      z.1.2.1.2 + 1 = z.2.2.1.2 then link (z.1.2.2,z.2.2.2) else true

def connections (j J : Counts g p) (addr : Labels g n p) (z : Fin n → Draws p H) : Prop :=
  ∀ t v r s i, addr t = some (r,i) → addr v = some (s,i) → r.val + 1 = s.val →
    bridgeOK (row j J i r (z t), row j J i s (z v))

variable {hH : 0 < H} {z : Fin n → Draws p H} {t v : Fin n} {i l : Fin g}
  {R S : Word p} {y : Table (Payload p) n} {e : Equiv.Perm (Fin n)}

theorem guard_fields (hg : g ≤ 2^p) (hc : Requested d addr)
    (ht : addr t = some (R,i)) :
    guardPair (fields hH j J z t R i, fields hH j J z v S l) = true ↔
      (i = l → R.val + 1 = S.val → bridgeOK (row j J i R (z t), row j J l S (z v))) := by
  have he : (i.val:Word p) = (l.val:Word p) ↔ i = l := ⟨group_eq hg, by rintro rfl; rfl⟩
  have hr : R+1 = S ↔ R.val + 1 = S.val := by
    rw [← next_rank hc ht]
    exact (ZMod.val_injective _).eq_iff.symm
  simp only [guardPair, fields, he, hr, true_and]
  split
  · rename_i h
    exact (link_iff hH _ _).trans ⟨fun hb _ _ => hb, fun hb => hb h.1 h.2⟩
  · rename_i h
    exact ⟨fun _ h₁ h₂ => False.elim (h ⟨h₁,h₂⟩), fun _ => rfl⟩

private theorem adjacent_keys {f : Fin n → ℕ} (hm : Monotone f)
    (ht : ∀ i, f i = f t → i = t) (hv : ∀ i, f i = f v → i = v)
    (he : f t + 1 = f v) : t.val + 1 = v.val := by
  have hlt : t < v := lt_of_not_ge (fun h => by have := hm h; omega)
  by_contra hn
  let i : Fin n := ⟨t.val+1, by omega⟩
  have hi : t < i := by simp [Fin.lt_def, i]
  have hj : i < v := by simp only [Fin.lt_def, i]; omega
  have ha := lt_of_le_of_ne (hm hi.le) (fun h => hi.ne' (ht i h.symm))
  have hb := lt_of_le_of_ne (hm hj.le) (fun h => hj.ne (hv i h))
  omega

private theorem guard_of_connections (hg : g ≤ 2^p) (hc : Requested d addr)
    (hy : ∀ t, y t = trim (packets hH (describe j J addr,z)) (e t))
    (hw : connections j J addr z) : adjacent guardPair y := by
  intro t v _
  by_cases ht : (y t).1 = true
  · by_cases hv : (y v).1 = true
    · obtain ⟨R,i,hi,hu⟩ := addr_of_live hy ht
      obtain ⟨S,l,hl,hv'⟩ := addr_of_live hy hv
      rw [hu, hv', guard_fields hg hc hi]
      rintro rfl h
      exact hw _ _ _ _ _ hi hl h
    · simp [guardPair, hv]
  · simp [guardPair, ht]

theorem sorted_checks (hg : g ≤ 2^p) (hc : Requested d addr) (hs : Sized H j J d)
    (hy : Permutes (trim (packets hH (describe j J addr,z))) y)
    (hm : Monotone (sortedKey y)) :
    adjacent guardPair y ↔ connections j J addr z := by
  obtain ⟨e,he⟩ := hy
  refine ⟨?_, guard_of_connections hg hc he⟩
  intro h t v R S i ht hv hrs
  have hb := hs.many hH i (lt_of_le_of_lt (by omega) (rank_lt hc hv))
  have hu : y (e.symm t) = fields hH j J z (e (e.symm t)) R i :=
    (he _).trans (packet_of_addr (by simpa using ht) hb)
  have hw : y (e.symm v) = fields hH j J z (e (e.symm v)) S i :=
    (he _).trans (packet_of_addr (by simpa using hv) hb)
  have h1 : (y (e.symm t)).1 = true := by rw [hu]; rfl
  have h2 : (y (e.symm v)).1 = true := by rw [hw]; rfl
  have hk : sortedKey y (e.symm t) + 1 = sortedKey y (e.symm v) := by
    rw [fields_key hg hu, fields_key hg hw, add_assoc, hrs]
  have ha := adjacent_keys hm (fun _ => keys_unique hg hc he h1)
    (fun _ => keys_unique hg hc he h2) hk
  have hpair := h _ _ ha
  rw [hu, hw, e.apply_symm_apply, e.apply_symm_apply, guard_fields hg hc ht] at hpair
  exact hpair rfl hrs

end HexagonV2.Factorial
