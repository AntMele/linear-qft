import LinearQFT.Control.Header

/-!
One script is sufficient for all layouts and all graph tables of a
fixed degree. It sees only the five integer parameters and the table.
The remaining fields in Plan are used in the proof.
-/

noncomputable section
namespace LinearQFT.Control
open Uniform Factory Scaling Assembly Blocks DecodeRAM

structure Plan (d : ℕ) where
  n : ℕ
  b : ℕ
  h : ℕ
  L : ℕ
  W : ℕ
  table : Mem
  blocks : Layout b n L
  nonempty : 0 < h
  room : 2*b+1 ≤ W
  capacity : 4*h ≤ W
  col : ∀ (i : Fin (4*h)) (j : Fin d), table .col i j < 2^W

namespace Plan

variable {d : ℕ}

def input (l : Plan d) :=
  initial l.W l.table l.n l.b l.h l.L (divide (copies l.L) (2*l.h))

def traces (w D : ℕ) (l : Plan d) := fullTraces l.blocks l.h w d D l.table

def effort (l : Plan d) := totalEffort l.n l.b l.L l.h

theorem drive (d w D : ℕ) :
    Drives (input (d := d)) (traces w D) effort := by
  have hn : Known (input (d := d)) Plan.n := ⟨.load 0 (.lit 0),fun _ => rfl⟩
  have hb : Known (input (d := d)) Plan.b := ⟨.load 1 (.lit 0),fun _ => rfl⟩
  have hh : Known (input (d := d)) Plan.h := ⟨.load 2 (.lit 0),fun _ => rfl⟩
  have hl : Known (input (d := d)) Plan.L := ⟨.load 3 (.lit 0),fun _ => rfl⟩
  have hB : Known (input (d := d)) (fun l => divide (copies l.L) (2*l.h)) :=
    ⟨.load 4 (.lit 0),fun _ => rfl⟩
  have hp (l : Plan d) : 0 < l.b := l.blocks.dimensions.2.2.1
  have u : RoundArgs (input (d := d)) (fun l => 2*l.b) Plan.h d :=
    ⟨hb.double,hh,fun l => by have := hp l; omega,Plan.nonempty,Plan.room,
      fun l => by change 3 ≤ l.W; have := hp l; have := l.room; omega,Plan.capacity,Plan.col⟩
  exact u.full Plan.blocks hb hn hl hB w D

theorem short {p n m W : ℕ} (hp : 0 < p) (hw : bits (n+Circuit.peak (4*m) p) ≤ W) :
    bits m ≤ W := by
  refine (bits_mono ?_).trans hw
  rw [Circuit.peak]
  nlinarith

variable (S : Setup) (E : Decoder.Explicit S.family) (e : ℕ) {n : ℕ}

def ofSetup (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) : Plan S.family.d where
  n := n
  b := block e n
  h := rowCount S e n
  L := (partition _ _ (block_pos e hn) hn).1
  W := fieldWidth S e n
  table := E.tables (thresholdBits S e n)
  blocks := layout e n hn
  nonempty := rows_pos _ _ _
  room := (enough S e hn h2).1
  capacity := by
    have he := (integer_sizes S (layout e n hn)).size
    exact he.trans (Nat.mul_le_mul_right _ (by unfold wordFactor; omega))
  col := by
    intro i j
    have hc := column_lt (E.tables_correct (thresholdBits S e n)) (code S e n).regular i j
    have hp := block_pos e hn
    have hw : bits (rowCount S e n) ≤ fieldWidth S e n :=
      short (p := 2*block e n) (n := n) (by omega) (enough S e hn h2).2
    exact hc.trans (lt_of_lt_of_le (bits_fit _) (Nat.pow_le_pow_right (by decide) hw))

theorem input_eq (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) :
    (ofSetup S E e hn h2).input = (Header.ofSetup S E e).boot n := by
  simp only [input,ofSetup,Header.state_eq S E e hn,partition_count,requests]

theorem input_fits (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) :
    ((Header.ofSetup S E e).boot n).Fits 2 := by
  have he := (enough S e hn h2).2
  have hp := block_pos e hn
  have hl := divide_le n hp
  have hg : divide (requests e n) (2*rowCount S e n) ≤ 2*n := by
    apply (divide_le _ (Nat.mul_pos (by decide) (rows_pos S e n))).trans
    unfold requests copies
    omega
  rw [Header.state_eq S E e hn]
  exact initial_fits ((bits_mono (Nat.le_add_right _ _)).trans he) (min_le_left _ _)
    (short (p := 2*block e n) (n := n) (by omega) he) hl hg

theorem total (hn : 0 < n) (h2 : bits n ^ 2 ≤ n) (h3 : bits n ^ 3 ≤ n) :
    (ofSetup S E e hn h2).effort ≤ stepFactor (factor S e) * n :=
  cost (layout e n hn) (integer_sizes S (layout e n hn)) h2 h3

end Plan
end LinearQFT.Control
