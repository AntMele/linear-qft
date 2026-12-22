import HexagonV2.Factorial.Pair

/-!
# Resource bounds for the row and its endpoints

Each slot takes a linear number of gates in the word width. The row
uses a single copy tree for the header, two layers for taking neighboring
slots, and two logarithmic-depth reductions. Only the two endpoints
are needed for the comparison with the neighboring ranks.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Scan
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
  {c q b d s t u w h H : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

private theorem all_slots :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p →
      Computes (fun x : Fin (2^h) → Slot p =>
          decide (∀ i, single (x i) = true) && decide (adjacent connects x))
        (c*(2^h*(p+1))) (c*(p+1)) := by
  obtain ⟨c,hc⟩ := compares_cost
  obtain ⟨a,ha⟩ := Local.boolean acceptSingle
  obtain ⟨b,hb⟩ := Local.boolean acceptPair
  obtain ⟨d,hd⟩ := threshold_cost
  obtain ⟨r,hr⟩ := Local.combine
  refine ⟨8*c+a+b+4*d+r+800,fun {p h} hh => ?_⟩
  have hs := all_cost hd (Fin (2^h)) (single_cost hc ha p)
  have he := adjacent_cost hd (connects_cost hc hb p) (2^h)
  apply (((hs.fork he).seq hr).mono ?_ ?_).change
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq]
  · have h1 : 1 ≤ 2^h := Nat.one_le_two_pow
    have h2 := Nat.mul_le_mul_right d h1
    have h3 := Nat.mul_le_mul_right r h1
    simp only [Slot, Status, Sample, width_bool, width_prod, width_word, Fintype.card_fin]
    ring_nf at h2 h3 ⊢
    omega
  · have hl : Nat.clog 2 (2^h) ≤ p :=
      ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl).trans hh
    have hz := Nat.mul_le_mul_left d hl
    rw [Fintype.card_fin]
    ring_nf at hz ⊢
    omega

theorem local_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p →
      Computes (fun x : Row p (2^h) => decide (localOK x))
        (c*(2^h*(p+1))) (c*(p+1)) := by
  obtain ⟨c,hc⟩ := compares_cost
  obtain ⟨a,ha⟩ := all_slots
  refine ⟨80*c+3100+a,fun {p h} hh => ?_⟩
  have he := (slot_cost hc hh).seq (ha hh)
  apply (he.mono ?_ ?_).change
  · intro x
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, local_iff]
  · rw [← Nat.add_mul]
  · rw [← Nat.add_mul]

private theorem pick_slot (A : Type) [Fintype A] [Reg A] [DecidableEq A] (i : Fin H) :
    Computes (fun x : Fin H → A => x i) (10*width A) 9 := by
  have he : Pick (fun x : Fin H → A => x i) := by
    refine ⟨⟨fun j => Sum.inl (i,j),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩,
      fun _ _ => rfl⟩
  exact he.compute

private theorem endpoint_cost (hc : Compares c) (hh : h ≤ p) (i : Fin (2^h)) :
    Computes (fun x : Row p (2^h) => point (slot x i))
      ((4*c+300)*(p+1)) ((4*c+300)*(p+1)) := by
  have hs := (pick_slot (Sample p) i).input (samples_layout p (2^h))
  have he := ((status_cost hc hh i).tensor hs).seq (point_cost p)
  apply he.mono
  · simp only [Sample, width_prod, width_word]
    ring_nf; omega
  · rw [max_eq_left (by ring_nf; omega)]
    ring_nf; omega

theorem ends_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p → ∀ hH : 0 < 2^h,
      Computes (ends (p:=p) hH) (c*(p+1)) (c*(p+1)) := by
  obtain ⟨c,hc⟩ := compares_cost
  refine ⟨2*(4*c+300),fun {p h} hh hH => ?_⟩
  have hl := endpoint_cost hc hh ⟨0,hH⟩
  have hr := endpoint_cost hc hh ⟨2^h-1,by omega⟩
  rw [mul_assoc, two_mul]
  exact hl.fork hr

theorem bridge_cost :
    ∃ c : ℕ, ∀ {p h : ℕ}, h ≤ p →
      Computes (fun z : Row p (2^h) × Row p (2^h) => decide (bridgeOK z))
        (c*(p+1)) (c*(p+1)) := by
  obtain ⟨a,ha⟩ := ends_cost
  obtain ⟨b,hb⟩ := link_cost
  refine ⟨2*a+b,fun {p h} hh => ?_⟩
  have hH : 0 < 2^h := by positivity
  have he := ((ha hh hH).tensor (ha hh hH)).seq (hb p)
  apply (he.mono ?_ ?_).change
  · intro z
    apply Bool.eq_iff_iff.mpr
    rw [link_iff, decide_eq_true_eq]
  · ring_nf; omega
  · rw [max_self]; ring_nf; omega

end HexagonV2.Factorial
