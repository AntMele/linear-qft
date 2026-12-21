import UnitaryQFT.Encoding.Select

/-! A sign or a rejection is recorded on the last bit. The lookup is
undone without erasing rejection. The product circuit occurs just once
between the forward and reverse lookups. -/

noncomputable section
namespace UnitaryQFT.Encoding
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
  [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B] {m g a : ℕ}

def flag : Option (Bool × Y) → Sq Bool
  | none => perm flipBit
  | some (false,_) => 1
  | some (true,_) => perm flipBit * rotation (1 : Word 1) * perm flipBit

omit [Reg Y] [Fintype Y] [DecidableEq Y] in
theorem flag_gates (p : Option (Bool × Y)) : Gates 3 (flag p) 3 0 := by
  rcases p with _|⟨(_|_),_⟩
  · exact Gates.X.mono (by decide) le_rfl
  · exact Gates.skip.mono (by decide) le_rfl
  · exact ((Gates.X.mul (Gates.phase (1 : Word 1) (by decide))).mul Gates.X)

def loadValue : Option (Bool × Y) → Y
  | none => zeros Y
  | some (_,y) => y

abbrev Staged (X Y B : Type) := ((X × Y) × B) × Bool

def route (p : Option (Bool × Y)) : Equiv.Perm (Staged X Y B) where
  toFun z := ((write (fun _ => loadValue p) z.1.1,z.1.2),z.2)
  invFun z := ((write (fun _ => loadValue p) z.1.1,z.1.2),z.2)
  left_inv := by intro z; simp only [write_involutive]
  right_inv := by intro z; simp only [write_involutive]

theorem route_gates (p : Option (Bool × Y)) :
    Gates 3 (perm (route (X := X) (B := B) p)) (width Y) 0 := by
  have hc := copy_subset (P := 3) (A := X) (Projection.const (loadValue p)) univ
  rw [card_univ] at hc
  exact ((hc.left B).left Bool).permute (fun _ => rfl)

def slot (U : Sq ((X × Y) × B)) (p : Option (Bool × Y)) : Sq (Staged X Y B) :=
  perm (route p) * (onRight ((X × Y) × B) (flag p) * onLeft U Bool) * perm (route p)

def start (X Y : Type) [DecidableEq X] [Reg Y] [DecidableEq Y] (z : B) : Op X (Staged X Y B) :=
  move (fun x => (((x,zeros Y),z),false))

omit [Reg X] [Reg B] in
theorem slot_entry (U : Sq ((X × Y) × B)) (p : Option (Bool × Y)) (z : B) (x y : X) :
    zeroBlock (start X Y z) (slot U p) x y =
      U ((x,loadValue p),z) ((y,loadValue p),z) * flag p false false := by
  rw [zeroBlock,slot,start,move_col]
  have hrow {A C D : Type} [DecidableEq D] [Fintype D]
      (f : A → D) (V : Op C D) (x : A) (y : C) :
      ((move f)ᴴ * V) x y = V (f x) y := by
    simp [Matrix.mul_apply,move,apply_ite (star : ℂ → ℂ),ite_mul]
  rw [hrow,← move_perm,move_col,move_perm,LinearQFT.perm_mul]
  change (onRight ((X × Y) × B) (flag p) * onLeft U Bool)
    ((write (fun _ : X => loadValue p) (x,zeros Y),z),false)
    ((write (fun _ : X => loadValue p) (y,zeros Y),z),false) = _
  rw [write_zero,write_zero,separate_entry]

omit [Reg X] [Reg B] in
theorem slot_block {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun r => F r.2 r.1))
    (p : Option (Bool × Y)) :
    zeroBlock (start X Y z) (slot U p) = diagonal (lookup F p) := by
  ext x y
  rw [slot_entry,← Taylor.init_entry z U,hu,Matrix.diagonal_apply,Matrix.diagonal_apply]
  rcases p with _|⟨(_|_),v⟩ <;> by_cases he : x = y <;>
    simp [flag,lookup,sign,loadValue,he,Matrix.mul_apply,perm,flipBit,
      rotation,minus_one]

end UnitaryQFT.Encoding
