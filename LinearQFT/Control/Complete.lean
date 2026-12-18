import LinearQFT.Control.Causality

/-!
For every stream of replies, even if its Born probability is zero,
there is exactly one branch of the physical execution. This upgrades
the inclusion of all circuit branches in the controller language to
equality of the two languages.
-/

namespace LinearQFT.Control
open Assembly Circuit

structure Dialogue {I : Type} (t : I → Tape) : Prop where
  complete : ∀ w, ∃ i, Follows w (t i)
  separated : Separated t

variable {I A B : Type} {J : I → Type} {t : I → Tape} {u : ∀ i, J i → Tape}

theorem Dialogue.one (a : Tape) (h : record a = []) :
    Dialogue (fun _ : Unit => a) :=
  ⟨fun w => ⟨(),Follows.empty h w⟩,fun i j => .inl (Subsingleton.elim i j)⟩

theorem Dialogue.thenDo (h : Dialogue t) (k : ∀ i, Dialogue (u i)) :
    Dialogue (fun o : Σ i, J i => t o.1 ++ u o.1 o.2) := by
  constructor
  · intro w
    obtain ⟨i,hi⟩ := h.complete w
    obtain ⟨j,hj⟩ := (k i).complete (fun a => w ((record (t i)).length+a))
    exact ⟨⟨i,j⟩,hi.append hj⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩
    rcases h.separated i j with rfl|hne
    · rcases (k i).separated a b with rfl|hne
      · exact .inl rfl
      · exact .inr (hne.before _)
    · exact .inr (hne.after _ _)

theorem Dialogue.rename (h : Dialogue t) (e : A ≃ I) : Dialogue (fun a => t (e a)) := by
  constructor
  · intro w
    obtain ⟨i,hi⟩ := h.complete w
    exact ⟨e.symm i,by simpa only [e.apply_symm_apply]⟩
  · intro a b
    exact (h.separated (e a) (e b)).imp_left (fun h => e.injective h)

theorem Dialogue.exactly (h : Dialogue t) (w : ℕ → Bool) : ∃! i, Follows w (t i) := by
  obtain ⟨i,hi⟩ := h.complete w
  exact ⟨i,hi,fun j hj => (h.separated j i).resolve_right (fun k => k.exclusive hj hi)⟩

theorem Dialogue.range (h : Dialogue t) {L : Traces}
    (hc : Causal L) (ht : ∀ i, t i ∈ L) : L = traceOf t := by
  ext a
  constructor
  · intro ha
    obtain ⟨w,hw⟩ := Follows.exists_stream a
    obtain ⟨i,hi⟩ := h.complete w
    exact ⟨i,hc.unique (ht i) ha hi hw⟩
  · rintro ⟨i,rfl⟩
    exact ht i

theorem dialogue_toss [Reg I] {l : List (Pos I)} (hl : Lists l) :
    Dialogue (toss (A := I) l) :=
  ⟨scan_complete hl (toss_record l),toss_sep hl⟩

theorem dialogue_scan [Reg I] {x : Frame I} {V : Sq I} {u : I → Tape} (h : Scans x V u) :
    Dialogue u := ⟨scans_complete h,scans_sep h⟩

variable [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  {S T : Set Wire} {x : Frame A} {y : Frame B} {F : Process A B} {v : F.Outcome → Tape}

theorem physical_dialogue (h : Exec S T x y F v) : Dialogue v := by
  induction h with
  | coherent h => exact Dialogue.one _ (emit_record h)
  | reset => exact Dialogue.one _ (clear_record _ _)
  | read h => have hh := dialogue_scan h; exact hh
  | bind _ _ h k => exact h.thenDo k
  | coins hl _ ih => exact (dialogue_toss hl).thenDo ih
  | left _ _ h | view _ _ _ h => exact h
  | rename _ e _ h => exact h.rename e

theorem no_extra_branches (C : Controller) (n : ℕ) (h : Exec S T x y F v)
    (ht : ∀ i, v i ∈ C.traces n) :
    C.traces n = traceOf v ∧ ∀ w, ∃! i, Follows w (v i) :=
  ⟨(physical_dialogue h).range (C.script.causal _) ht,(physical_dialogue h).exactly⟩

end LinearQFT.Control
