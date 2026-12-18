import LinearQFT.Memory.Graph

/-!
A pass needs the previous bit of each label, a bounded carry for each
syndrome and the incoming column of measured bits. The output array does
not enter the next pass.
-/

namespace LinearQFT.Compact
open Decoder DecodeRAM RAM

abbrev Column (m : ℕ) := Fin m → Fin 2

structure Buffer (h D : ℕ) where
  last : Column (4*h)
  carry : Fin h → Fin (D+1)

variable {h d D p k : ℕ} {G : Graph (4*h) h} {g : Grid h d D}

def column (v : Fin h → Word p) (k : ℕ) : Column h :=
  fun i => ⟨digit (v i).val k,digit_lt _ _⟩

def narrow (v : Fin h → Word p) (k : ℕ) : Fin h → Word 1 :=
  fun i => ↑(column v k i).val

theorem narrow_bit (v : Fin h → Word p) (k : ℕ) (i : Fin h) :
    digit (narrow v k i).val 0 = digit (v i).val k := by
  simp only [narrow,column,ZMod.val_natCast,pow_one]
  rw [Nat.mod_eq_of_lt (digit_lt _ _)]
  simp [digit]

theorem narrow_plane (v : Fin h → Word p) (k : ℕ) :
    plane (narrow v k) 0 = plane v k := by
  ext i
  have he := narrow_bit v k i
  rw [digit_if,digit_if] at he
  rw [mem_plane,mem_plane,bit,bit]
  split at he <;> split at he <;> simp_all

def inject (g : Grid h d D) (u : Buffer h D) (y : Column h) : Mem := fun b i j =>
  if i = 0 then
    match b with
    | .last => if hj : j < 4*h then (u.last ⟨j,hj⟩).val else Grid.mem g b i j
    | .carry => if hj : j < h then (u.carry ⟨j,hj⟩).val else Grid.mem g b i j
    | .syndrome => if hj : j < h then (y ⟨j,hj⟩).val else Grid.mem g b i j
    | _ => Grid.mem g b i j
  else Grid.mem g b i j

theorem inject_fits (g : Grid h d D) (u : Buffer h D) (y : Column h) :
    Fits (Grid.mem g) (unitShape h d D) (inject g u y) := by
  have hh : 4*h + D + 2 ≤ (unitShape h d D).cap := by
    rw [unitShape,cap_eq,limit]
    omega
  constructor
  · intro b i j h'
    by_cases hi : i = 0
    · have h₁ : ¬ j < 4*h := by omega
      have h₂ : ¬ j < h := by omega
      subst i
      cases b <;> simp [inject,h₁,h₂]
    · simp [inject,hi]
  · intro b j _
    cases b <;> simp only [inject, ↓reduceIte] <;> try exact Grid.bounded g _ _ _
    all_goals
      split
      · exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) (by omega)
      · exact Grid.bounded g _ _ _

theorem inject_tables (ht : Tables G (Grid.mem g)) (u : Buffer h D) (y : Column h) :
    Tables G (inject g u y) := by
  constructor
  · intro i j; simp [inject]; exact ht.col i j
  · intro i j; simp [inject]; exact ht.row i j
  · exact ht.rowLen
  · intro i j; simp [inject]; exact ht.adjacent i j
  · exact ht.adjLen

def run (g : Grid h d D) (u : Buffer h D) (y : Column h) :=
  advance.exec (unitShape h d D) (fun _ => 0) (inject g u y)

theorem run_fits (g : Grid h d D) (u : Buffer h D) (y : Column h) :
    throughout (unitShape h d D) (Fits (Grid.mem g) (unitShape h d D))
      (fun _ => 0) (inject g u y) advance ∧
    expand (Grid.mem g) (unitShape h d D) (pack (unitShape h d D) (run g u y)) =
      run g u y := pass_storage (inject_fits g u y)

def clip (n x : ℕ) : Fin (n+1) := ⟨min x n,Nat.lt_succ_of_le (min_le_right _ _)⟩

def pass (g : Grid h d D) (u : Buffer h D) (y : Column h) : Buffer h D :=
  let b := run g u y
  ⟨fun i => clip 1 (b .last 0 i),fun j => clip D (b .carry 0 j)⟩

def Agrees (u : Buffer h D) (r : Registers (4*h) h) : Prop :=
  (∀ i, (u.last i).val = if i ∈ r.last then 1 else 0) ∧
  (∀ j, (u.carry j).val = r.carry j)

end LinearQFT.Compact
