import LinearQFT.Compiler.Refill

/-! Inject the spare phase state. Only the second outcome needs a doubled angle. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

namespace Injection

def mark (a : (Bool × Bool) × Bool) := (a.1,a.2 ^^ a.1.1)

def test : Process (Bool × Cell) (Bool × Bool) :=
  (Program.before (move mark) (readRight Cell Bool)).coords (Equiv.refl Cell)
    (Equiv.prodAssoc _ _ _).symm

theorem test_cost (S : Bank) : Sim S test 10 0 := by
  have hh : Reversible 3 mark 1 0 := Adder.firstLast_cost
  exact ((Sim.fixed (Runtime.coherent (of_gates hh.gate))).pre
    (Sim.fixed (Runtime.read Cell Bool))).view (Wiring.refl Cell) (Wiring.assoc _ _ _).symm

def replace : Op Cell (Bool × Cell) :=
  (appendKet Cell (cat 1)).submatrix (Equiv.prodAssoc Bool Bool Bool).symm (Equiv.refl Cell)

theorem replace_cost (S : Bank) : Sim S (Process.single replace) 2 0 := by
  have he : appendKet Cell (cat 1) = onRight Cell hadamard * zeroIn Cell Bool := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,zeroIn,append_product,append_product,right_product]
    have hh : hadamard *ᵥ basis (zeros Bool) = cat 1 := by
      funext b
      cases b <;> simp [mulVec,dotProduct,hadamard,cat,amp]
    rw [hh]
  have h : Sim S (Process.single (onRight Cell hadamard)) 1 0 :=
    (Sim.fixed (Runtime.coherent Discrete.had)).right Cell
  rw [replace,he]
  exact ((Sim.fixed (Runtime.reset Cell Bool)).single_mul h).view
    (Wiring.assoc _ _ _).symm (Wiring.refl Cell)

def price (b : Bool) : ℕ := if b then 1 else 0
def adjust (c : ℂ) (b : Bool) : Sq Bool := if b then phase (c^2) else 1

def next (c : ℂ) (b : Bool) :=
  Process.single (onLeft (adjust c b) Cell * replace)

def inject (c : ℂ) := test.bind (next c)

theorem cost {c : ℂ} (h : Sim S (Process.single (phase (c^2))) 0 1) :
    Weighted S (inject c) 12 (fun i => price i.1) := by
  refine (test_cost S).choose (C := Bool × Cell) (H := next c)
    (p := price) (k := 2) ?_ ?_
  · intro (b : Bool)
    have hh : Sim S (Process.single (adjust c b)) 0 (price b) := by
      cases b
      · exact .fixed (.coherent .skip)
      · exact h
    have hu : Sim S (Process.single (onLeft (adjust c b) Cell)) 0 (price b) := hh.left Cell
    have ht := (replace_cost S).single_mul hu
    rw [zero_add] at ht
    exact ht
  · intro (b : Bool)
    cases b <;> decide

theorem test_entry (x z y a u b : Bool) :
    test.K b (a,u) (x,z,y) = if (a,u,b) = (x,z,y ^^ x) then 1 else 0 := by
  change ((readRight Cell Bool).K b * move mark) (a,u) ((x,z),y) = _
  rw [readRight_mul]
  simp [move,mark,and_assoc]

theorem next_entry (c : ℂ) (b x z y a u : Bool) :
    (next c b).K () (x,z,y) (a,u) = (adjust c b) x a * (if z = u then sc 1 else 0) := by
  change (onLeft (adjust c b) Cell * replace) (x,z,y) (a,u) = _
  simp [Matrix.mul_apply,replace,appendKet,cat,amp,Fintype.sum_prod_type,onLeft_apply,
    Prod.mk.injEq,ite_and]

def factor (c : ℂ) (i : (inject c).Outcome) := sc 1 * amp c i.1

theorem correct (c : ℂ) (i : (inject c).Outcome) :
    (inject c).K i * appendKet Bool (cell c true) =
      factor c i • (appendKet Bool (cell c false) * phase c) := by
  rcases i with ⟨b,⟨⟩⟩
  ext ⟨x,z,y⟩ a
  rw [apply_append, Matrix.smul_apply, smul_eq_mul, append_apply]
  change ∑ j : Cell, ((next c b).K () * test.K b) (x,z,y) (a,j) * _ = _
  simp only [Matrix.mul_apply, Fintype.sum_prod_type,next_entry,test_entry,Prod.mk.injEq,
    ite_and,mul_ite,mul_zero,mul_one]
  simp only [Fintype.sum_bool,cell,pairKet,cat,factor,adjust,phase,diagonal_apply,amp]
  cases x <;> cases a <;> cases b <;> cases z <;> simp [amp] <;> ring_nf <;> simp

end Injection

end LinearQFT.Compiler
