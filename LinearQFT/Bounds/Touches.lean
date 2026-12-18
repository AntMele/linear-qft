import LinearQFT.Assembly.Exec
import LinearQFT.Bounds.Lower

/-!
Deriving the lower bound directly for the physical instruction model.
A free random bit touches no wire. Each charged instruction names one
or two wires.
-/

namespace LinearQFT.Physical
open Assembly Circuit

def operands : Pulse → List Wire
  | .coin _ => []
  | .cx i j => [i,j]
  | .H i | .X i | .read i _ | .rotate i _ _ | .reset i => [i]

def charge : Pulse → ℕ
  | .coin _ => 0
  | _ => 1

def touches (t : Tape) := t.flatMap operands
def count (t : Tape) := (t.map charge).sum

@[simp] theorem touches_append (t u : Tape) : touches (t++u) = touches t ++ touches u :=
  List.flatMap_append

theorem count_le (t : Tape) : count t ≤ t.length := by
  induction t with
  | nil => exact le_rfl
  | cons p t ih =>
    change count t ≤ _ at ih
    change charge p + count t ≤ t.length+1
    have hc : charge p ≤ 1 := by cases p <;> simp [charge]
    rw [add_comm]
    exact Nat.add_le_add ih hc

theorem touches_length (t : Tape) : (touches t).length ≤ 2*count t := by
  induction t with
  | nil => exact le_rfl
  | cons p t ih =>
    change (operands p ++ touches t).length ≤ 2*(charge p + count t)
    rw [List.length_append]
    have hp : (operands p).length ≤ 2*charge p := by cases p <;> simp [operands,charge]
    omega

variable {A B : Type} [Reg A] [Reg B] {x : Frame A} {y : Frame B} {w : Wire} {v : Bool}

theorem reset_touches {l : List (Pos A)} (hl : Lists l) (x : Frame A) (i : Pos A) :
    x i ∈ touches (clear x l) := by
  exact List.mem_flatMap.mpr ⟨_,List.mem_map.mpr ⟨i,hl.2 i,rfl⟩,List.mem_cons_self⟩

theorem read_touches {V : Sq A} {t : A → Tape} (h : Scans x V t) (a : A) (i : Pos A) :
    x i ∈ touches (t a) := by
  obtain ⟨_,_,R,l,g,h,rfl⟩ := h
  let j := R.wire.symm i
  have he : x (R.wire j) = x i := by simp [j]
  have hr : Pulse.read (x i) (atBit a j) ∈ scan x R.wire l g a := by
    refine List.mem_flatMap.mpr ⟨j,h.lists.2 j,?_⟩
    simp [he]
  exact List.mem_flatMap.mpr ⟨_,hr,List.mem_cons_self⟩

/-- State a has value v at physical position w. -/
def Here (x : Frame A) (a : A) (w : Wire) (v : Bool) :=
  ∃ i, x i = w ∧ atBit a i = v

theorem Here.view {e : A ≃ B} (h : View e x y) (a : A) :
    Here y (e a) w v ↔ Here x a w v := by
  obtain ⟨r,hr⟩ := h.positions
  constructor
  · rintro ⟨i,hi,hb⟩
    exact ⟨r i,(hr i).1.symm.trans hi,((hr i).2 a).symm.trans hb⟩
  · rintro ⟨i,hi,hb⟩
    obtain ⟨j,rfl⟩ := r.surjective i
    exact ⟨j,(hr j).1.trans hi,((hr j).2 a).trans hb⟩

theorem Here.pair_iff (a : A) (b : B) :
    Here (pair x y) (a,b) w v ↔ Here x a w v ∨ Here y b w v := by
  constructor
  · rintro ⟨i|i,hi,hb⟩
    · exact .inl ⟨i,hi,hb⟩
    · exact .inr ⟨i,hi,hb⟩
  · rintro (⟨i,hi,hb⟩|⟨i,hi,hb⟩)
    · exact ⟨.inl i,hi,hb⟩
    · exact ⟨.inr i,hi,hb⟩

def Preserved (x : Frame A) (y : Frame B) (U : Op A B) (t : Tape) :=
  ∀ (w : Wire), w ∉ touches t → ∀ (b : B) (a : A), U b a ≠ 0 →
    ∀ v, Here x a w v → Here y b w v

end LinearQFT.Physical
