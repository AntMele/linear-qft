import LinearQFT.Memory.Pass

/-!
The one-column RAM run produces the same stream as decoding with all
syndrome columns present, on arbitrary inputs. In particular it agrees
even if a call to the binary decoder fails.
-/

namespace LinearQFT.Compact
open Decoder DecodeRAM RAM

variable {h d D p k : ℕ} {G : Graph (4*h) h} {g : Grid h d D}
  {v : Fin h → Word p} {u : Buffer h D} {r : Registers (4*h) h}

theorem pass_correct (ht : Tables G (Grid.mem g)) (hr : G.Regular d)
    (hb : G.Bounded D) (hu : Agrees u r) (v : Fin h → Word p) (k : ℕ) :
    Agrees (pass g u (column v k)) (G.advance d D v k r) := by
  let a := inject g u (column v k)
  let r' : Registers (4*h) h := ⟨r.last,r.carry,fun _ => 0⟩
  have hx : Words (a .syndrome) (narrow v k) := by
    intro t ht j
    have := show t = 0 by omega
    subst t
    rw [narrow_bit]
    simp [a,inject,column]
  have hy : AtLayer a 0 r' := by
    constructor
    · intro i; simpa [a,inject,r'] using hu.1 i
    · intro j; simpa [a,inject,r'] using hu.2 j
    · simp
  have hc : ∀ j, r.carry j ≤ D := by
    intro j
    rw [← hu.2 j]
    exact Nat.le_of_lt_succ (u.carry j).isLt
  have hh := (advance_spec (inject_tables ht u (column v k)) hr hb hx hy hc
    (by simp [r']) (by decide) (l := fun _ => 0) rfl).2
  have hx' : G.streamInput (narrow v k) 0 r'.carry r'.last =
      G.streamInput v k r.carry r.last := by
    rw [Graph.streamInput,narrow_plane]
    rfl
  let b := run g u (column v k)
  have he : HasMask (b .last 0) (G.advance d D v k r).last := by
    simpa only [Graph.advance,hx'] using hh.last
  have hf : ∀ j : Fin h, b .carry 0 j = (G.advance d D v k r).carry j := by
    simpa only [Graph.advance,hx'] using hh.carry
  constructor
  · intro i
    change min (b .last 0 i) 1 = _
    rw [he i]
    split <;> rfl
  · intro j
    change min (b .carry 0 j) D = _
    rw [hf j]
    exact min_eq_left (Graph.nextCarry_bound hb hc _ _)

abbrev Sheet (m p : ℕ) := Fin p → Column m

/-- Only the next output column is written. -/
def appendColumn {m : ℕ} (a : Sheet m p) (k : ℕ) (x : Column m) : Sheet m p :=
  if hk : k < p then Function.update a ⟨k,hk⟩ x else a

def readColumns (g : Grid h d D) (v : Fin h → Word p) :
    ℕ → Buffer h D × Sheet (4*h) p
  | 0 => (⟨fun _ => 0,fun _ => 0⟩,fun _ _ => 0)
  | k+1 =>
    let a := readColumns g v k
    let u := pass g a.1 (column v k)
    (u, appendColumn a.2 k u.last)

theorem read_buffer (ht : Tables G (Grid.mem g)) (hr : G.Regular d)
    (hb : G.Bounded D) (v : Fin h → Word p) (k : ℕ) :
    Agrees (readColumns g v k).1 (G.stream d D v k) := by
  induction k with
  | zero => simp [readColumns,Agrees,Graph.stream]
  | succ k ih => exact pass_correct ht hr hb ih v k

end LinearQFT.Compact
