import LinearQFT.Circuit.Diagonal

/-! Controlled phases from two CNOTs and three one-bit phases.
A second application of the same identity gives an exact Toffoli. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix
open scoped Real

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {p P : ℕ}

def half (t : Word p) : Word (p+1) := ↑t.val

theorem double_half (t : Word p) : χ (half t) * χ (half t) = χ t := by
  rw [half, χ_nat, χ_turn t, ← turn_add]
  congr 1
  rw [pow_succ]
  ring

theorem cancel_phase (t : Word p) : χ t * χ (-t) = 1 := by rw [← χ_add, add_neg_cancel, χ_zero]

def both (t : Word p) (x y : Bool) : ℂ := if x && y then χ t else 1

theorem both_eq (t : Word p) (x y : Bool) :
    (if x then χ (half t) else 1) * (if y then χ (half t) else 1) *
      (if y ^^ x then χ (-half t) else 1) = both t x y := by
  cases x <;> cases y <;> simp [both, double_half, cancel_phase]

theorem controlled (t : Word p) (hp : p+1 ≤ P) :
    Phase P (fun z : Bool × Bool => both t z.1 z.2) 5 0 :=
  ((((Phase.single (half t) hp).left Bool).mul ((Phase.single (half t) hp).right Bool)).mul
    (Phase.pairParity (-half t) hp)).change (fun z => both_eq t z.1 z.2)

theorem controlled_on (i j : Pos A) (h : j ≠ i) (t : Word p) (hp : p+1 ≤ P) :
    Phase P (fun z : A => both t (atBit z i) (atBit z j)) 5 0 :=
  ((controlled t hp).left _).view (Wiring.pair i j h)

abbrev Three := (Bool × Bool) × Bool

def triple (t : Word p) (x y z : Bool) : ℂ := if x && y && z then χ t else 1

theorem triple_eq (t : Word p) (x y z : Bool) :
    both (half t) x z * both (half t) y z * both (-half t) (y ^^ x) z = triple t x y z := by
  cases x <;> cases y <;> cases z <;> simp [both, triple, double_half, cancel_phase]

theorem controlled_twice (t : Word p) (hp : p+2 ≤ P) :
    Phase P (fun z : Three => triple t z.1.1 z.1.2 z.2) 17 0 := by
  have hx : Phase P (fun z : Three => both (half t) z.1.1 z.2) 5 0 :=
    ((controlled (half t) hp).left _).view (Wiring.swapLast _ _ _)
  have hy (u : Word (p+1)) : Phase P (fun z : Three => both u z.1.2 z.2) 5 0 :=
    ((controlled u hp).right _).view (Wiring.assoc _ _ _)
  exact ((hx.mul (hy (half t))).mul
    ((hy (-half t)).through (Reversible.cnot.left Bool))).change
      (fun z => triple_eq t z.1.1 z.1.2 z.2)

theorem minus_one : χ (1 : Word 1) = -1 := by
  have h := χ_nat 1 1
  rw [Nat.cast_one, Nat.cast_one, pow_one (2:ℝ), turn, show 2 * π * (1/2) = π by ring,
    phase, Complex.exp_pi_mul_I] at h
  exact h

def ccx (z : Three) : Three := (z.1, z.2 ^^ (z.1.1 && z.1.2))

theorem toggle (c y z : Bool) :
    ∑ t : Bool, hadamard y t * ((if c && t then (-1:ℂ) else 1) * hadamard t z) =
      if y = (z ^^ c) then (1:ℂ) else 0 := by
  cases c <;> cases y <;> cases z <;>
    norm_num [hadamard, sc_mul]

theorem sandwich :
    onRight (Bool × Bool) hadamard *
      (diagonal (fun z : Three => triple (1 : Word 1) z.1.1 z.1.2 z.2) *
        onRight (Bool × Bool) hadamard) = move ccx := by
  ext ⟨i,y⟩ ⟨j,z⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases h : i = j
  · subst j
    simpa [onRight_apply, diagonal_mul, ite_mul, mul_ite, triple, minus_one, move, ccx]
      using toggle (i.1 && i.2) y z
  · simp [onRight_apply, diagonal_mul, ite_mul, mul_ite, h, move, ccx]

theorem toffoli (hp : 3 ≤ P) : Reversible P ccx 19 0 :=
  ((Gates.H.right _).mul ((controlled_twice (1 : Word 1) hp).gate.mul
    (Gates.H.right _))).congr sandwich

end LinearQFT.Circuit
