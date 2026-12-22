import UnitaryQFT.Printer.Word

/-! The width computation does not need a gate list. Replacing every tape constructor by the empty tape preserves all numerical results and can only reduce the time. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

def shape : Cell → Cell
  | .num x => .num x
  | .pair a b => .pair (shape a) (shape b)
  | .store _ => .tape []

structure Matches (x y : Run) : Prop where
  shape_eq : shape x.out = shape y.out
  cost_le : x.cost ≤ y.cost

theorem match_val {x y : Cell} (h : shape x = shape y) : x.val = y.val := by
  have he (v : Cell) : (shape v).val = v.val := by cases v <;> rfl
  rw [←he x,←he y,h]

theorem match_left {x y : Cell} (h : shape x = shape y) :
    shape x.left = shape y.left := by
  have he (v : Cell) : (shape v).left = shape v.left := by cases v <;> rfl
  rw [←he x,←he y,h]

theorem match_right {x y : Cell} (h : shape x = shape y) :
    shape x.right = shape y.right := by
  have he (v : Cell) : (shape v).right = shape v.right := by cases v <;> rfl
  rw [←he x,←he y,h]

theorem match_num {x : Cell} {n : ℕ} (h : shape x = shape (.num n)) : x = .num n := by
  cases x <;> simp_all [shape,Cell.tape]

def Prog.widths : Prog → Prog
  | .input => .input
  | .lit n => .lit n
  | .fork a b => .fork a.widths b.widths
  | .left a => .left a.widths
  | .right a => .right a.widths
  | .bind a b => .bind a.widths b.widths
  | .op o a b => .op o a.widths b.widths
  | .branch t a b => .branch t.widths a.widths b.widths
  | .loop n a b => .loop n.widths a.widths b.widths
  | _ => .empty

theorem iterate.matches {x y : Run} {f g : ℕ → Cell → Run} (h : Matches x y)
    (t : ∀ i a b, shape a = shape b → Matches (f i a) (g i b)) (k : ℕ) :
    Matches (iterate f x k) (iterate g y k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have w := t k _ _ ih.shape_eq
    exact ⟨w.shape_eq, Nat.add_le_add_right (Nat.add_le_add ih.cost_le w.cost_le) _⟩

theorem Prog.match_widths (p : Prog) (t : Bank) {x y : Cell} (h : shape x = shape y) :
    Matches (p.widths.run t x) (p.run t y) := by
  induction p generalizing x y with
  | input => exact ⟨h,le_rfl⟩
  | lit n => exact ⟨rfl,le_rfl⟩
  | fork a b u v =>
    exact ⟨congrArg₂ Cell.pair (u h).shape_eq (v h).shape_eq,
      Nat.add_le_add_right (Nat.add_le_add (u h).cost_le (v h).cost_le) _⟩
  | left a u => exact ⟨match_left (u h).shape_eq,Nat.add_le_add_right (u h).cost_le _⟩
  | right a u => exact ⟨match_right (u h).shape_eq,Nat.add_le_add_right (u h).cost_le _⟩
  | bind a b u v =>
    have w := v (u h).shape_eq
    exact ⟨w.shape_eq,Nat.add_le_add_right (Nat.add_le_add (u h).cost_le w.cost_le) _⟩
  | op o a b u v =>
    dsimp only [widths,run]
    rw [match_val (u h).shape_eq,match_val (v h).shape_eq]
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add (u h).cost_le (v h).cost_le) _⟩
  | branch a b c u v w =>
    dsimp only [widths,run]
    rw [match_val (u h).shape_eq]
    split
    · exact ⟨(w h).shape_eq,Nat.add_le_add_right (Nat.add_le_add (u h).cost_le (w h).cost_le) _⟩
    · exact ⟨(v h).shape_eq,Nat.add_le_add_right (Nat.add_le_add (u h).cost_le (v h).cost_le) _⟩
  | loop n a b u v w =>
    dsimp only [widths,run]
    rw [match_val (u h).shape_eq]
    have z := iterate.matches (f:=fun i s => b.widths.run t (.pair x (.pair (.num i) s)))
      (g:=fun i s => b.run t (.pair y (.pair (.num i) s))) (v h)
      (fun i s l h' => w (congrArg₂ Cell.pair h (congrArg (Cell.pair (.num i)) h')))
      (n.run t y).out.val
    exact ⟨z.shape_eq,Nat.add_le_add_right (Nat.add_le_add (u h).cost_le z.cost_le) _⟩
  | empty => exact ⟨rfl,le_rfl⟩
  | single a _ | append a b _ _ | rev a _ | range a b _ _ | walk a b _ _ =>
    refine ⟨rfl,?_⟩
    simp only [widths,run,Nat.mul_succ]
    omega

variable {S T : Frame} {r : T → S} {n : S → ℕ}

theorem FastNat.erase (v : FastNat S n) (h : Over T S r)
    (b : ∀ i, shape (T.input i) = shape (S.input (r i))) : FastNat T (fun i => n (r i)) := by
  obtain ⟨p,hp,tp⟩ := v.quick
  have t (i : T) : Matches (p.widths.run (T.bank i) (T.input i))
      (p.run (S.bank (r i)) (S.input (r i))) := by
    rw [h.tables]
    exact p.match_widths _ (b i)
  refine ⟨⟨p.widths,fun i => match_num ?_,(tp.pull h).le (fun i => (t i).cost_le)⟩,
    v.bits.pull h⟩
  exact (t i).shape_eq.trans (congrArg shape (hp (r i)))

end UnitaryQFT.Preprocessing.Wired.Printer
