import UnitaryQFT.Classical.TranslateOverlap
import UnitaryQFT.Classical.Discard

/-! Gate lists with specified input and output layouts. The comparison
is on clean inputs only. In particular, sequential composition must
account for all the amplitude left on the work wires by earlier calls. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix

abbrev State (n : ℕ) := Fin n → Bool

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] {n N : ℕ} {d δ : ℝ}
  {gs ts : List (Gate n)} {x y z : A → State n} {U V : Sq A}

noncomputable section

def Acts (gs : List (Gate n)) (x y : A → State n) (U : Sq A) (d : ℝ) : Prop :=
  Near (run gs * move x) (move y * U) d

omit [DecidableEq A] in
theorem Acts.thenDo (h : Acts gs x y U d) (k : Acts ts y z V δ) (hu : IsIso U) :
    Acts (gs ++ ts) x z (V * U) (d+δ) := by
  rw [Acts,run_append,Matrix.mul_assoc,← Matrix.mul_assoc (move z)]
  apply chain (post (run_iso ts) h)
  rw [← Matrix.mul_assoc]
  exact pre hu k

theorem Acts.inverse (h : Acts gs x y U d) (hu : IsIso U) :
    Acts (Binary.backwards gs) y x Uᴴ d := by
  have hw := run_iso gs
  unfold Acts at *
  rw [Binary.backwards_correct]
  have hi := reverse_near (pre (adj_iso hu) (post (adj_iso hw) h))
  rw [← Matrix.mul_assoc (run gs)ᴴ (run gs),hw.gram,Matrix.one_mul,
    Matrix.mul_assoc, Matrix.mul_assoc (move y),Matrix.mul_eq_one_comm.mp hu.gram,
    Matrix.mul_one] at hi
  exact hi

omit [DecidableEq A] [DecidableEq B] in
theorem Acts.reindex (h : Acts gs x y U d) (r c : B ≃ A) :
    Acts gs (x ∘ c) (y ∘ r) (U.submatrix r c) d := by
  have k := Near.coords h (Equiv.refl _) c
  rw [← Matrix.submatrix_mul_equiv _ _ _ r] at k
  exact k

omit [DecidableEq A] in
theorem Acts.finish (h : Acts gs x y U d) (he : run ts * move y = move z) :
    Acts (gs ++ ts) x z U d := by
  rw [Acts,run_append,Matrix.mul_assoc,← he,Matrix.mul_assoc]
  exact post (run_iso ts) h

omit [DecidableEq A] [DecidableEq B] in
theorem Acts.restrict {J : Op B A} {T : Sq B} {x' y' : B → State n}
    (h : Acts gs x y U d) (hj : IsIso J) (hi : move x * J = move x')
    (ho : move y * (U * J) = move y' * T) :
    Acts gs x' y' T d := by
  rw [Acts,← hi,← ho,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact pre hj h

theorem iso_of_injective {D : Type} [Fintype D] [DecidableEq D]
    {f : A → D} (h : Function.Injective f) : IsIso (move f) := by
  apply isIso_gram
  ext i j
  rw [move_col, Matrix.conjTranspose_apply,Matrix.one_apply]
  by_cases e : i = j
  · simp [move,e]
  · simp [move,e,show f j ≠ f i from h.ne (Ne.symm e)]

end
end UnitaryQFT.Preprocessing.Listing
