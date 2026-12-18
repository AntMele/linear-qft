import LinearQFT.Control.Agreement

/-! No lookahead for any of the input routines or their continuations. -/

namespace LinearQFT.Control
open Assembly Circuit Factory Resource

variable {A : Type} [Reg A] {x : Frame A} {l : List (Pos A)} {P g : ℕ} {V : Sq A}

def Separated {I : Type} (t : I → Tape) := ∀ a b, a = b ∨ Diverge (t a) (t b)

theorem toss_sep (hl : Lists l) : Separated (toss (A := A) l) := by
  intro a b
  have he (r : List (Pos A)) (h : ∀ i, i ∉ r → atBit a i = atBit b i) :
      a = b ∨ Diverge (toss r a) (toss r b) := by
    induction r with
    | nil =>
      exact .inl (Reg.enc.injective (funext fun i => h i (by simp)))
    | cons i r ih =>
      by_cases hi : atBit a i = atBit b i
      · have ht (j : Pos A) (hj : j ∉ r) : atBit a j = atBit b j := by
          by_cases hj' : j = i
          · exact hj'.symm ▸ hi
          · exact h j (by simp [hj,hj'])
        rcases ih ht with hh|hh
        · exact .inl hh
        · right
          change Diverge (.coin (atBit a i) :: toss r a) (.coin (atBit b i) :: toss r b)
          rw [hi]
          exact hh.before [_]
      · exact .inr ⟨[],none,_,_,toss r a,toss r b,hi,rfl,rfl⟩
  exact he l (fun i hi => (hi (hl.2 i)).elim)

theorem scan_sep {R : Readout P V g} {gate : A → Pos A → Tape} (h : Ordered x R l gate) :
    Separated (scan x R.wire l gate) := by
  intro a b
  let f := fun r => scan x R.wire r gate
  have he (r : List (Pos A)) (hs : r.Pairwise fun i j => R.time i ≤ R.time j)
      (hu : ∀ i, i ∉ r → atBit a i = atBit b i) : a = b ∨ Diverge (f r a) (f r b) := by
    induction r with
    | nil =>
      exact .inl (Reg.enc.injective (funext fun i => hu i (by simp)))
    | cons i r ih =>
      rw [List.pairwise_cons] at hs
      have hg := h.causal a b i (by
        intro j hj
        apply hu
        intro hj'
        rcases List.mem_cons.mp hj' with rfl|hh
        · exact lt_irrefl _ hj
        · exact (hs.1 _ hh).not_gt hj)
      have hd (z : A) : f (i::r) z =
          gate z i ++ Pulse.read (x (R.wire i)) (atBit z i) :: f r z := by
        simp [f,scan]
      rw [hd,hd,hg]
      by_cases hi : atBit a i = atBit b i
      · have ht (j : Pos A) (hj : j ∉ r) : atBit a j = atBit b j := by
          by_cases hj' : j = i
          · exact hj'.symm ▸ hi
          · exact hu j (by simp [hj,hj'])
        rcases ih hs.2 ht with hh|hh
        · exact .inl hh
        · right
          rw [hi]
          exact (hh.before [.read (x (R.wire i)) (atBit b i)]).before _
      · exact .inr ⟨gate b i,some (x (R.wire i)),_,_,f r a,f r b,hi,rfl,rfl⟩
  exact he l h.sorted (fun i hi => (hi (h.lists.2 i)).elim)

theorem scans_sep {t : A → Tape} (h : Scans x V t) : Separated t := by
  obtain ⟨_,_,_,_,_,ho,rfl⟩ := h
  exact scan_sep ho

theorem Sensor.separated (r : Sensor) : Separated r.tape := by
  cases r with
  | toss p m => exact toss_sep (A := Wires p m) (Lists.group p m)
  | check x p m => exact scans_sep (A := Wires p m) (check_correct x p m)
  | meter x p => exact scans_sep (A := Word p) (meter_correct x p)
  | pair x p => exact scans_sep (A := Pair p) (observe_correct (cell x p) (Lists.pair p))
  | discard x p m => exact scans_sep (A := Wires p m) (observe_correct (group x p m) (Lists.group p m))
  | release x y p h => exact scans_sep (A := Checks p h) (observe_correct (checks x y p h) (Lists.checks p h))

theorem Causal.sensor (r : Sensor) (L : r.Reply → Traces) (h : ∀ i, Causal (L i)) :
    Causal (respond r L) := by
  rintro _ ⟨i,u,hu,rfl⟩ _ ⟨j,v,hv,rfl⟩
  rcases r.separated i j with rfl|hne
  · rcases h i _ hu _ hv with rfl|hne
    · exact .inl rfl
    · exact .inr (hne.before _)
  · exact .inr (hne.after _ _)

theorem Script.causal (s : State) (k : Script) : Causal (k.paths s) := by
  induction k generalizing s with
  | basic => exact Causal.fixedTape _
  | seq a b ha hb => exact (ha s).seq (hb s)
  | test v a b ha hb => rw [paths]; split <;> first | exact ha _ | exact hb _
  | loop _ _ ih => exact Causal.each (fun _ => ih _)
  | product _ _ _ ih => exact ih _
  | sense q _ ih => exact Causal.sensor _ _ (fun _ => ih _)
  | decode _ _ _ _ _ ih => exact ih _

end LinearQFT.Control
