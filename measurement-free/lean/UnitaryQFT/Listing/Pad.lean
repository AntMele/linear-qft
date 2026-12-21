import UnitaryQFT.Listing.Clear

/-! A short transform produces the correct data in reversed bit
order after clearing the padding and reversing all P output wires. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {s t w n : ℕ} {d : ℝ} {gs us : List (Gate n)} {x y z : A → State n} {U V : Sq A}

omit [DecidableEq A] in
theorem Acts.applyExact (h : Acts gs x y U d) (he : run us * move y = move z * V) :
    Acts (gs ++ us) x z (V * U) d := by
  rw [Acts,run_append,Matrix.mul_assoc,←Matrix.mul_assoc (move z),←he,Matrix.mul_assoc]
  exact post (run_iso us) h

theorem move_init (f : A × B → State n) (b : B) :
    move f * init A b = move (fun x => f (x,b)) := by
  ext i j
  simp [init,appendKet,Matrix.mul_apply,Fintype.sum_prod_type,move,mul_ite]

omit [Fintype A] [DecidableEq A] in
theorem reverse_line (f : A → Word n) (w : ℕ) :
    run (reversal n w) * move (line w ∘ f) = move (line w ∘ reflected ∘ f) := by
  ext i j
  rw [move_col]
  have h := congrArg (fun M => M i (f j)) (reversal_run n w)
  dsimp only at h
  rw [move_col] at h
  exact h

theorem reflect_zero (t : ℕ) : reflected (0 : Word t) = 0 := by
  apply bit_ext
  intro i
  change Fin t at i
  rw [reflected_bit]; simp

def padded (s t w : ℕ) (gs : List (Gate (s+t+w))) :=
  gs ++ clear s t w ++ reversal (s+t) w

theorem padded_length (s t w : ℕ) (gs : List (Gate (s+t+w))) :
    (padded s t w gs).length ≤ gs.length+9*(s+t) := by
  rw [padded,List.length_append,List.length_append,reversal_length]
  have := clear_length s t w
  omega

noncomputable def zerosBelow (t : ℕ) (x : Word s) := joinWord x (0 : Word t)

theorem padded_correct (s t : ℕ) {gs : List (Gate (s+t+w))}
    (h : Acts gs (line w) (line w) (qft (s+t)) d) :
    Acts (padded s t w gs) (line w ∘ zerosBelow t)
      (line w ∘ zerosBelow t ∘ reflected) (qft s) d := by
  have hc := (h.reindex (packOut s t) (joinEquiv s t)).applyExact (clear_matrix s t w)
  let f (z : Word s) := packOut s t (z,0)
  have he : Acts (gs ++ clear s t w) (line w ∘ zerosBelow t)
      (line w ∘ f) (qft s) d := by
    refine hc.restrict (init_iso (0 : Word t)) ?_ ?_
    · rw [move_init]
      rfl
    · rw [remove_padding (plus_iso t) (plus_zero t),←Matrix.mul_assoc,move_init]
      rfl
  apply he.finish
  rw [reverse_line]
  congr 1
  funext z
  simp [f,reflected_out,reflect_zero,zerosBelow]

end UnitaryQFT.Preprocessing.Listing
