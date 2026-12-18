import LinearQFT.Classical.Count

/-! Local implementation of the symmetric differences in one pivot step. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd
open scoped symmDiff

variable {m h p d D : ℕ} {a : Mem} {G : Graph m h}

theorem toggle_spec {n : ℕ} {u : Mask n} {l : Env} {k : Bank} {i : Fin n} {x : Val}
    (hu : HasMask (a k 0) u) (hx : x.eval (shape m h p d D) a l = i) :
    let b := (toggle k x).exec (shape m h p d D) l a
    (∀ k', k' ≠ k → b k' = a k') ∧ HasMask (b k 0) (u ∆ {i}) := by
  have hw : 1 ≤ limit m h p d D := by unfold limit; omega
  simp only [toggle, exec, eval, hx, Nat.zero_min, cap_eq, min_eq_left hw,
    loadMask hu i hw]
  constructor
  · intro j hj; simp [write, hj]
  intro j
  rw [write_here, Function.update_apply]
  by_cases e : j = i
  · subst j
    by_cases hh : i ∈ u <;> simp [mem_symmDiff, hh]
  · have hh : j.val ≠ i.val := Fin.val_injective.ne e
    simp [hh, hu j, mem_symmDiff, e]

def initial (u : Mask m) (t : ℕ) : Mask m :=
  (univ.filter fun i : Fin u.card => i.val < t).image (u.orderEmbOfFin rfl)

theorem initial_zero (u : Mask m) : initial u 0 = ∅ := by simp [initial]

theorem initial_end (u : Mask m) : initial u u.card = u := by
  ext j
  simp only [initial, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact orderEmbOfFin_mem _ _ _
  · intro hj
    obtain ⟨i,hi⟩ := (u.orderIsoOfFin rfl).surjective ⟨j,hj⟩
    exact ⟨i,i.isLt,congrArg Subtype.val hi⟩

theorem initial_step (u : Mask m) {t : ℕ} (ht : t < u.card) :
    initial u (t+1) = initial u t ∆ {u.orderEmbOfFin rfl ⟨t,ht⟩} := by
  ext j
  simp only [initial, mem_image, mem_filter, mem_univ, true_and, mem_symmDiff, mem_singleton]
  by_cases he : j = u.orderEmbOfFin rfl ⟨t,ht⟩
  · subst j
    simp
  · simp only [he, not_false_eq_true, and_true, false_and, or_false]
    constructor
    · rintro ⟨i,hi,rfl⟩
      have hh : i.val ≠ t := fun e => he (congrArg _ (Fin.ext e))
      exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i,by omega,rfl⟩

theorem changes_spec (ht : Tables G a) (hr : G.Regular d)
    {U : Mask h} (hu : HasMask (a .unsat 0) U) {i : Fin m}
    (l : Env) (hi : l .head = i) :
    let b := changeChecks.exec (shape m h p d D) l a
    (∀ k, k ≠ .unsat → b k = a k) ∧ HasMask (b .unsat 0) (U ∆ G.col i) := by
  let I := fun t (b : Mem) => (∀ k, k ≠ .unsat → b k = a k) ∧
    HasMask (b .unsat 0) (U ∆ initial (G.col i) t)
  have he : initial (G.col i) d = G.col i := by rw [← hr i,initial_end]
  suffices hh : I d (changeChecks.exec (shape m h p d D) l a) by simpa [I, he] using hh
  unfold changeChecks
  apply loop_spec I (by simp [I,initial_zero,hu])
  intro t b htb hb
  have htd : t < d := htb
  have ht' : t < (G.col i).card := by rw [hr i]; exact htd
  let j := (G.col i).orderEmbOfFin rfl ⟨t,ht'⟩
  have hh : (load .col (.reg .head) (.reg .edge) : Val).eval (shape m h p d D)
      b (Function.update l .edge t) = j := by
    have hm : i.val ≤ limit m h p d D := small _ (i.isLt.le.trans (le_max_left _ _))
    have hj : j.val ≤ limit m h p d D := small _ (j.isLt.le.trans (le_max_right _ _))
    have htk : t ≤ limit m h p d D := by unfold limit; omega
    simp only [eval, Function.update_self, Function.update_of_ne (show Var.head ≠ Var.edge by decide),
      hi, hb.1 .col (by decide), cap_eq, min_eq_left hm, min_eq_left htk]
    rw [ht.col i ⟨t,ht'⟩]
    exact min_eq_left hj
  obtain ⟨hframe,hm⟩ := toggle_spec hb.2 hh
  refine ⟨fun k hk => (hframe _ hk).trans (hb.1 _ hk),?_⟩
  rw [initial_step _ ht', ← symmDiff_assoc]
  exact hm

end LinearQFT.DecodeRAM
