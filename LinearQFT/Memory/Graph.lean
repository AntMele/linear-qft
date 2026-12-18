import LinearQFT.Memory.Invariant

/-!
The read-only table needs a constant number of words per vertex.
We retain fixed-width rows even when the right degrees differ.
-/

namespace LinearQFT.Compact
open RAM DecodeRAM Decoder

variable {h d D : ℕ}

abbrev unitShape (h d D : ℕ) := shape (4*h) h 1 d D

def stride (d D : ℕ) := d+D+d*D+1

abbrev Grid (h d D : ℕ) :=
  Bank → Fin (4*h) → Fin (stride d D) → Fin ((unitShape h d D).cap+1)

def raw (a : Mem) (b : Bank) (i j : ℕ) :=
  match b with
  | .rowLen | .adjLen => a b 0 i
  | .col | .row | .adjacent => a b i j
  | _ => 0

def grid (h d D : ℕ) (a : Mem) : Grid h d D :=
  fun b i j => ⟨min (raw a b i j) (unitShape h d D).cap, Nat.lt_succ_of_le (min_le_right _ _)⟩

namespace Grid

def atIdx (g : Grid h d D) (b : Bank) (i j : ℕ) :=
  if u : i < 4*h ∧ j < stride d D then (g b ⟨i,u.1⟩ ⟨j,u.2⟩).val else 0

def mem (g : Grid h d D) : Mem := fun b i j =>
  match b with
  | .rowLen | .adjLen => atIdx g b j 0
  | _ => atIdx g b i j

theorem bounded (g : Grid h d D) (b : Bank) (i j : ℕ) :
    mem g b i j ≤ (unitShape h d D).cap := by
  have hh (t k : ℕ) : atIdx g b t k ≤ (unitShape h d D).cap := by
    unfold atIdx
    split
    · exact Nat.le_of_lt_succ (Fin.isLt _)
    · exact Nat.zero_le _
  cases b <;> exact hh _ _

end Grid

variable {a : Mem} {G : Graph (4*h) h}

theorem grid_read {b : Bank} {i j : ℕ} (hi : i < 4*h) (hj : j < stride d D)
    (hx : raw a b i j ≤ (unitShape h d D).cap) :
    Grid.atIdx (grid h d D a) b i j = raw a b i j := by
  rw [Grid.atIdx,dif_pos ⟨hi,hj⟩]
  exact min_eq_left hx

theorem tables (ht : Tables G a) (hr : G.Regular d) (hb : G.Bounded D) :
    Tables G (Grid.mem (grid h d D a)) := by
  have hcap : 4*h ≤ (unitShape h d D).cap := by simp [unitShape,limit]; omega
  have hspace : 0 < stride d D := by unfold stride; omega
  constructor
  · intro i j
    rw [← ht.col i j]
    change Grid.atIdx _ _ _ _ = _
    apply grid_read (b := .col) i.isLt
    · have := j.isLt; have := hr i; unfold stride; omega
    · change a .col i j ≤ _
      rw [ht.col i j]
      have := ((G.col i).orderEmbOfFin rfl j).isLt
      omega
  · intro i j
    rw [← ht.row i j]
    change Grid.atIdx _ _ _ _ = _
    apply grid_read (b := .row) (show i.val < 4*h by omega)
    · have := j.isLt; have := hb i; unfold stride; omega
    · change a .row i j ≤ _
      rw [ht.row i j]
      exact (Fin.isLt _).le.trans hcap
  · intro i
    rw [← ht.rowLen i]
    change Grid.atIdx _ _ _ _ = _
    apply grid_read (b := .rowLen) (show i.val < 4*h by omega) hspace
    change a .rowLen 0 i ≤ _
    rw [ht.rowLen i]
    exact (hb i).trans (by unfold unitShape; rw [cap_eq]; unfold limit; omega)
  · intro i j
    rw [← ht.adjacent i j]
    change Grid.atIdx _ _ _ _ = _
    apply grid_read (b := .adjacent) i.isLt
    · have := j.isLt; have := G.affected_bound hr hb i; unfold stride; omega
    · change a .adjacent i j ≤ _
      rw [ht.adjacent i j]
      exact (Fin.isLt _).le.trans hcap
  · intro i
    rw [← ht.adjLen i]
    change Grid.atIdx _ _ _ _ = _
    apply grid_read (b := .adjLen) i.isLt hspace
    change a .adjLen 0 i ≤ _
    rw [ht.adjLen i]
    exact (G.affected_bound hr hb i).trans
      (by unfold unitShape; rw [cap_eq]; unfold limit; omega)

end LinearQFT.Compact
