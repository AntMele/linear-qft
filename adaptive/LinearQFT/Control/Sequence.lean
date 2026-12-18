import LinearQFT.Control.Feedback

/-! Composition rules for exact sets of possible records. -/

namespace LinearQFT.Control
open Assembly

variable {I J : Type} {L M N : Traces} {u v : Tape} {r : Sensor}

theorem follow_assoc (L M N : Traces) :
    follow (follow L M) N = follow L (follow M N) := by
  ext t
  constructor
  · rintro ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,rfl⟩
    exact ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,(List.append_assoc _ _ _).symm⟩
  · rintro ⟨a,ha,_,⟨b,hb,c,hc,rfl⟩,rfl⟩
    exact ⟨_,⟨a,ha,b,hb,rfl⟩,c,hc,List.append_assoc _ _ _⟩

theorem follow_empty (L : Traces) : follow L (fixed []) = L := by
  ext t
  simp [follow,fixed]

theorem follow_fixed (u v : Tape) : follow (fixed u) (fixed v) = fixed (u++v) := by
  ext t
  simp [follow,fixed,eq_comm]

theorem follow_before (u : Tape) (f : I → Tape) :
    follow (fixed u) (traceOf f) = traceOf (fun i => u ++ f i) := by
  ext t
  constructor
  · rintro ⟨_,rfl,_,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,rfl,_,⟨i,rfl⟩,rfl⟩

theorem follow_after (f : I → Tape) (v : Tape) :
    follow (traceOf f) (fixed v) = traceOf (fun i => f i ++ v) := by
  ext t
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,rfl,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,rfl,rfl⟩

theorem follow_pair (f : I → Tape) (g : J → Tape) :
    follow (traceOf f) (traceOf g) = traceOf (fun z : I × J => f z.1 ++ g z.2) := by
  ext t
  constructor
  · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩

theorem respond_fixed (r : Sensor) (u : r.Reply → Tape) :
    respond r (fun z => fixed (u z)) = traceOf (fun z => r.tape z ++ u z) := by
  ext t
  simp [respond,fixed,traceOf]

theorem respond_pair (r : Sensor) (f : r.Reply → J → Tape) :
    respond r (fun z => traceOf (f z)) =
      traceOf (fun z : r.Reply × J => r.tape z.1 ++ f z.1 z.2) := by
  ext t
  constructor
  · rintro ⟨i,_,⟨j,rfl⟩,rfl⟩
    exact ⟨(i,j),rfl⟩
  · rintro ⟨⟨i,j⟩,rfl⟩
    exact ⟨i,_,⟨j,rfl⟩,rfl⟩

namespace Drives
variable {X : Type} {s : Scope X} {q : X → Sensor} {g : X → ℕ}

theorem reply {t : ∀ i, (q i).Reply → Tape} (hq : Queries s q)
    (ht : Writes (received s q) (fun j => t j.1 j.2) (fun j => g j.1)) :
    Drives s (fun i => traceOf (fun z => (q i).tape z ++ t i z))
      (fun i => g i + (q i).work) := by
  exact (sense (L := fun i z => fixed (t i z)) (g := g) hq ht.drives).change
    (fun i => respond_fixed _ _)

theorem feedback {t : ∀ i, (q i).Reply → Tape} (hq : Queries s q)
    (ht : Drives (received s q) (fun j => fixed (t j.1 j.2)) (fun j => g j.1)) :
    Drives s (fun i => traceOf (fun z => (q i).tape z ++ t i z))
      (fun i => g i + (q i).work) := by
  exact (sense (L := fun i z => fixed (t i z)) (g := g) hq ht).change
    (fun i => respond_fixed _ _)

theorem replies {A : X → Type} {t : ∀ i, (q i).Reply → A i → Tape} (hq : Queries s q)
    (ht : Drives (received s q) (fun j => traceOf (t j.1 j.2)) (fun j => g j.1)) :
    Drives s (fun i => traceOf (fun z : (q i).Reply × A i => (q i).tape z.1 ++ t i z.1 z.2))
      (fun i => g i + (q i).work) := by
  exact (sense (L := fun i z => traceOf (t i z)) (g := g) hq ht).change
    (fun i => respond_pair _ _)

end Drives
end LinearQFT.Control
