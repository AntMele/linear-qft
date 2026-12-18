import LinearQFT.Assembly.Order

/-!
A destructive measurement is a list of one-bit circuits and readouts.
Causality is checked on the actual emitted pulses, including the
integer angle numerators. The order of the list respects the times
in the proof of orthogonality.
-/

namespace LinearQFT.Assembly
open Circuit Matrix

variable {A : Type} [Reg A] {x : Frame A} {P g : ℕ} {V : Sq A}

def scan (x : Frame A) (r : Equiv.Perm (Pos A)) (l : List (Pos A))
    (gate : A → Pos A → Tape) (a : A) :=
  l.flatMap fun i => gate a i ++ [.read (x (r i)) (atBit a i)]

structure Ordered (x : Frame A) (R : Readout P V g) (l : List (Pos A))
    (gate : A → Pos A → Tape) : Prop where
  lists : Lists l
  sorted : l.Pairwise fun i j => R.time i ≤ R.time j
  emit : ∀ a i, Emit ∅ (one (x (R.wire i))) (R.gate a i) (gate a i)
  causal : ∀ a b i, (∀ j, R.time j < R.time i → atBit a j = atBit b j) → gate a i = gate b i

def Scans (x : Frame A) (V : Sq A) (t : A → Tape) : Prop :=
  ∃ (P g : ℕ) (R : Readout P V g) (l : List (Pos A)) (gate : A → Pos A → Tape),
    Ordered x R l gate ∧ t = scan x R.wire l gate

theorem Ordered.scans {R : Readout P V g} {l : List (Pos A)} {gate : A → Pos A → Tape}
    (h : Ordered x R l gate) : Scans x V (scan x R.wire l gate) :=
  ⟨_,_,_,_,_,h,rfl⟩

theorem Scans.fits {t : A → Tape} (h : Scans x V t) (a : A) : Fits (Set.range x) (t a) := by
  obtain ⟨p,g,R,l,v,h,rfl⟩ := h
  intro u hu
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hu
  rcases List.mem_append.mp hi with hi|hi
  · have hg : Good ∅ (one (x (R.wire i))) :=
      ⟨fun a b _ => Subsingleton.elim (α := Unit) a b,fun _ => by simp⟩
    apply ((h.emit a i).fits hg).mono _ _ hi
    rintro z (⟨j,rfl⟩|hz)
    · exact ⟨R.wire i,rfl⟩
    · exact False.elim hz
  · rw [List.mem_singleton] at hi
    subst u
    exact ⟨R.wire i,rfl⟩

theorem scan_budget {l : List (Pos A)} (hl : Lists l) (r : Equiv.Perm (Pos A))
    {gate : A → Pos A → Tape} (h : ∀ a i, Budget P g (gate a i)) (a : A) :
    Budget P ((g+1)*width A) (scan x r l gate a) := by
  have hh (i : Pos A) (_ : i ∈ l) :
      Budget P (g+1) (gate a i ++ [.read (x (r i)) (atBit a i)]) :=
    (h a i).append (Budget.single (Nat.zero_le _))
  have H := Budget.loop hh
  rw [hl.length, Nat.mul_comm] at H
  exact H

def observe (x : Frame A) (l : List (Pos A)) (a : A) :=
  scan x (Equiv.refl _) l (fun _ _ => []) a

theorem observe_correct [DecidableEq A] (x : Frame A) {l : List (Pos A)} (hl : Lists l) :
    Scans x (1 : Sq A) (observe x l) := by
  have hh : Ordered x (Readout.computational 0 A) l (fun _ _ => []) := by
    refine ⟨hl,?_,fun _ _ => Emit.skip,fun _ _ _ _ => rfl⟩
    exact hl.1.imp (fun _ => le_rfl)
  exact hh.scans

theorem observe_budget (x : Frame A) {l : List (Pos A)} (hl : Lists l) (a : A) :
    Budget P (width A) (observe x l a) := by
  simpa only [zero_add,one_mul] using
    (scan_budget (x := x) (gate := fun _ _ => []) (g := 0)
      hl (Equiv.refl _) (fun _ _ => Budget.nil (P := P)) a)

def toss (l : List (Pos A)) (a : A) : Tape := l.map fun i => .coin (atBit a i)

theorem toss_budget {l : List (Pos A)} (hl : Lists l) (a : A) :
    Budget P (width A) (toss l a) := by
  have hh : Budget P l.length (toss l a) := Budget.each (fun _ _ => Nat.zero_le _)
  rw [hl.length] at hh
  exact hh

end LinearQFT.Assembly
