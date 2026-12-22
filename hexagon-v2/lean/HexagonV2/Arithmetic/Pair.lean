import HexagonV2.Arithmetic.Carry

/-!
# Arithmetic on a pair of words

Each intermediate sum stays in two words. We use a carry-propagating
adder only once, when an ordinary binary output is required.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

def plus (x : Saved s × Saved s) : Saved s :=
  compress (compress (x.1,x.2.1),x.2.2)

theorem plus_value (x y : Saved s) : value (plus (x,y)) = value x + value y := by
  simp only [plus,compress_value]
  rw [add_assoc]
  rfl

theorem plus_cost :
    ∃ C : ℕ, ∀ s, Computes (plus (s:=s)) (s*C) C := by
  obtain ⟨C,h⟩ := compress_cost
  refine ⟨C+10+C+9,fun s => ?_⟩
  have ha := ((h s).onFirst (Word s)).input (Wiring.assoc (Saved s) (Word s) (Word s)).symm
  have hb := ((Pick.snd (Word s) (Word s)).compute.onSecond (Saved s))
  exact ((ha.fork hb).seq (h s)).mono (by simp only [width_word,mul_add]; nlinarith) (by omega)

theorem compute_move {A : Type} [Reg A] [Fintype A] [DecidableEq A] {f : A → A}
    (h : Moves f g d) : Computes f (width A*9+g) (9+d) :=
  .direct ((duplicate A).seq (h.right A)) (by omega)
    (fun x => congrArg (fun z : A × A => (z.1,f z.2)) (toggle_zero (fun t => t) x))

theorem plus_word (s : ℕ) :
    Moves (fun z : Saved s => (z.1,z.2+z.1)) (378*s+10) (378*s+9) := by
  exact (Moves.atom (add_cost le_rfl s)).mono (by omega) (by omega)

theorem read_cost (s : ℕ) :
    Computes (value (s:=s)) (406*s+10) (378*s+27) := by
  have h := (compute_move (plus_word s)).seq (Pick.snd (Word s) (Word s)).compute
  exact (h.change (v:=value) (by intros; simp [value,add_comm])).mono
    (by simp only [width_prod,width_word]; omega) (by omega)

def start (x : Word s) : Saved s := (x,0)

theorem start_value (x : Word s) : value (start x) = x := add_zero _

theorem start_cost (s : ℕ) : Computes (start (s:=s)) (s*10) 9 := by
  have h := (Computes.copy (Word s)).fork (Computes.zero (Word s) (Word s))
  exact (h.change (v:=start) (fun _ => by simp [start])).mono
    (by simp only [width_word]; omega) (by omega)

variable {I : Type} [Fintype I] [DecidableEq I]

def zip (x : (I → Saved s) × (I → Saved s)) : I → Saved s :=
  fun i => plus (x.1 i,x.2 i)

theorem zip_cost {C : ℕ} (h : ∀ s, Computes (plus (s:=s)) (s*C) C) :
    Computes (zip (s:=s) (I:=I)) (Fintype.card I*(s*C)) C :=
  by
  have hh := ((h s).rows I).input (split_layout I (Saved s) (Saved s)).symm
  exact hh.change (fun x => funext (fun i => rfl))

omit [Fintype I] [DecidableEq I] in
theorem zip_value (x y : I → Saved s) (i : I) :
    value (zip (x,y) i) = value (x i) + value (y i) := plus_value _ _

end HexagonV2.Arithmetic
