import LinearQFT.Circuit.Syndrome
import LinearQFT.Implementation.Adaptive

/-! Initial checks, independent twirling coins, and the complete correction round. -/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Resource Matrix

variable {p m h w P : ℕ}

theorem coins_uniform (p m : ℕ) : Factory.coins p m = Law.uniform (Wires p m) := by
  unfold Factory.coins Law.iid Law.uniform
  congr 1
  funext x
  simp [Wires]
  rw [← mul_inv, inv_pow]

theorem fresh_program (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (h w : ℕ) :
    Program P (Process.prepare (Factory.coins p (4*h)) (fresh w) (Checks p h))
      ((5*w+98)*(4*h)*p) (3*(4*h)*p+p+1) ((4*h)*(2*p)) := by
  rw [coins_uniform, Process.prepare]
  have hc := Program.coins (I := Wires p (4*h)) (fun z =>
    Program.prepend (A := Checks p h) (fresh_cost h3 hp h1 w z))
  refine hc.mono ?_ ?_ ?_
  · rw [wires_width]
    exact le_of_eq (by ring)
  · rw [checks_width, wires_width]
    exact le_of_eq (by ring)
  · rw [wires_width, add_zero]

def roundFactor (w d : ℕ) := 5*w+172*d+160

theorem round_program (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (C : Code h) (w : ℕ) :
    Program P (Factory.round C p w) (roundFactor w C.d*(4*h)*p)
      (3*(4*h)*p+p+1) ((4*h)*(2*p)) := by
  refine ((fresh_program h3 hp h1 h w).seq
    (controller_cost h3 (by omega : p ≤ P) C)).mono ?_ ?_ (by omega)
  · unfold roundFactor
    nlinarith [fix_bound h1 h C.d]
  · apply max_le le_rfl
    exact le_of_eq (by ring)

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]

theorem init_program (hp : p+1 ≤ P) (h : ℕ) :
    Program P (Factory.init A p h) ((2*h)*((5*p+4)*p)) (width A+(4*h)*p) 0 := by
  refine (Program.append (seeds_cost hp h)).mono ?_ ?_ le_rfl
  · rw [checks_width]
    exact le_of_eq (by ring)
  · rw [checks_width]
    exact le_of_eq (by ring)

end LinearQFT.Circuit
