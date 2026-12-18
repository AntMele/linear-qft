import LinearQFT.Control.Controller

/-!
A response stream supplies one bit at each read or random draw. A finite
tape follows the stream if all these bits agree. The rest of the stream
is unconstrained.
-/

namespace LinearQFT.Control
open Assembly Circuit

def replyBit : Pulse → Option Bool
  | .read _ b | .coin b => some b
  | _ => none

def record (t : Tape) := t.filterMap replyBit
def Follows (w : ℕ → Bool) (t : Tape) := ∀ i (hi : i < (record t).length), (record t)[i] = w i

variable {t u : Tape} {w : ℕ → Bool}

@[simp] theorem record_append (t u : Tape) : record (t++u) = record t ++ record u :=
  List.filterMap_append

@[simp] theorem clear_record {I : Type} (x : I → Wire) (l : List I) : record (clear x l) = [] := by
  induction l with
  | nil => rfl
  | cons i l ih => exact ih

theorem emit_record {A : Type} [Reg A] [Fintype A] [DecidableEq A] {x : Frame A} {S : Set Wire}
    {U : Sq A} (h : Emit S x U t) : record t = [] := by
  induction h with
  | skip | H | X | phase | cnot => rfl
  | seq _ _ h k => simp [h,k]
  | left _ _ h | view _ _ h => exact h
  | clean _ _ _ _ h => simp [h]

theorem Follows.empty (he : record t = []) (w : ℕ → Bool) : Follows w t := by
  simp [Follows,he]

theorem Follows.exists_stream (t : Tape) : ∃ w, Follows w t := by
  refine ⟨fun i => (record t)[i]?.getD false,fun i hi => ?_⟩
  simp [hi]

theorem Follows.append (ht : Follows w t) (hu : Follows (fun i => w ((record t).length+i)) u) :
    Follows w (t++u) := by
  unfold Follows
  rw [record_append]
  intro i hi
  by_cases hh : i < (record t).length
  · rw [List.getElem_append_left hh,ht]
  · rw [List.getElem_append_right (by omega),hu]
    dsimp only
    rw [Nat.add_sub_of_le (by omega)]

variable {A : Type} [Reg A] {x : Frame A} {l : List (Pos A)} {P g : ℕ} {V : Sq A}

theorem toss_record (l : List (Pos A)) (a : A) :
    record (toss l a) = l.map (atBit a) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change atBit a i :: record (toss l a) = _
    rw [ih,List.map_cons]

theorem scan_record {R : Readout P V g} {gate : A → Pos A → Tape} (h : Ordered x R l gate)
    (a : A) : record (scan x R.wire l gate a) = l.map (atBit a) := by
  rw [scan,record,List.filterMap_flatMap,List.map_eq_flatMap]
  apply congrArg (fun f => l.flatMap f)
  funext i
  rw [List.filterMap_append,show List.filterMap replyBit (gate a i) = [] from emit_record (h.emit a i)]
  rfl

theorem scan_complete {f : A → Tape} (hl : Lists l)
    (h : ∀ a, record (f a) = l.map (atBit a)) (w : ℕ → Bool) : ∃ a, Follows w (f a) := by
  classical
  let a := (Reg.enc (A := A)).symm (fun i => w (l.idxOf i))
  refine ⟨a,?_⟩
  unfold Follows
  rw [h]
  intro i hi
  rw [List.getElem_map,atBit]
  simp only [a,Equiv.apply_symm_apply,List.idxOf_getElem hl.1]

theorem scans_complete {f : A → Tape} (h : Scans x V f) (w : ℕ → Bool) :
    ∃ a, Follows w (f a) := by
  obtain ⟨_,_,_,_,_,ho,rfl⟩ := h
  exact scan_complete ho.lists (scan_record ho) w

end LinearQFT.Control
