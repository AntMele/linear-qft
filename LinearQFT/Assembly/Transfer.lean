import LinearQFT.Assembly.Coupling

/-!
Figure 2(b). Swap the output back to the data wires before measuring
the old input. The auxiliary span can then be reused for the next block.
-/

noncomputable section
namespace LinearQFT.Assembly
open Circuit Resource Matrix

variable {a p P : ℕ} {S : Set Wire}

def returnTape (x y : Span) (t : Word a) :=
  swapWords x y a ++ meterTape y t ++ bump x (-t)

def plusTape (a : ℕ) := clear (word transfer a) (List.finRange a) ++ spread transfer a

def blockTape (x : Span) (c : Cell) (o : Pair p × Word a) :=
  (plusTape a ++ coupleTape c (blocks x a p) (temp a) o.1) ++ returnTape x transfer o.2

theorem swap_read (x y : Span) (a : ℕ) :
    Exec S (S ∪ Set.range (word y a)) (words x y a) (word x a)
      (measureLeft (Inject.meterRows a) (Word a))
      (fun o : Word a => swapWords x y a ++ meterTape y o) := by
  have hh := (Exec.coherent (swap_words_correct (S := S) x y a)).pre
    (Exec.read (x := word x a) (meter_correct y a))
  refine hh.rename (G := measureLeft (Inject.meterRows a) (Word a)) (Equiv.refl (Word a)) ?_
  intro o
  ext i ⟨r,s⟩
  change ((readLeft (Word a) (Word a)).K o * onLeft (Inject.meterRows a) (Word a)) i (r,s) =
    (((readRight (Word a) (Word a)).K o * onRight (Word a) (Inject.meterRows a)) *
      perm (Equiv.prodComm (Word a) (Word a))) i (r,s)
  rw [← move_perm,move_col,readLeft_mul,readRight_mul,onLeft_apply,onRight_apply]
  rfl

theorem return_correct (ha : Arithmetic S a) (x y : Span) :
    Exec S (S ∪ Set.range (word y a)) (words x y a) (word x a)
      (Inject.transfer a) (returnTape (a := a) x y) :=
  (swap_read x y a).post (V := fun t => perm (Inject.shiftBack t))
    (v := fun t : Word a => bump x (-t))
    (fun t : Word a => Exec.coherent (shift_correct (ha.enlarge Set.subset_union_left) x (-t)))

theorem word_subset (x : Span) (h : a ≤ p) : Set.range (word x a) ⊆ Set.range (word x p) := by
  rintro _ ⟨i,rfl⟩
  change Fin a at i
  exact ⟨(⟨i.val,i.isLt.trans_le h⟩ : Fin p),rfl⟩

theorem Arithmetic.narrow (h : Arithmetic S p) (ha : a ≤ p) : Arithmetic S a :=
  ⟨h.mem,word_injective _ _,(word_subset _ ha).trans h.pad.2⟩

theorem Arithmetic.away (h : Arithmetic S p) (a : ℕ) :
    Arithmetic (S \ Set.range (word transfer a)) p := by
  refine ⟨⟨h.mem,?_⟩,h.pad.1,?_⟩
  · rintro ⟨i,hi⟩; cases hi
  · rintro _ ⟨i,rfl⟩
    refine ⟨h.pad.mem i,?_⟩
    rintro ⟨j,hj⟩; cases hj

theorem block_correct (hw : work p ⊆ S) (ha : a ≤ p) (x : Span) (c : Cell) :
    Exec S (S ∪ Set.range (cell c p)) (pair (word x a) (cell c p)) (word x a)
      (Inject.blockUse a p) (blockTape (a := a) (p := p) x c) := by
  let T := S \ Set.range (word transfer a)
  have he : T ∪ Set.range (word transfer a) = S :=
    Set.diff_union_of_subset ((word_subset transfer ha).trans (Set.subset_union_right.trans hw))
  have hg : Good T (word transfer a) :=
    ⟨word_injective _ _,fun i h => h.2 ⟨i,rfl⟩⟩
  have hp := (Exec.append (x := word x a) hg (Lists.fin a) (spread_correct transfer a)).left
    (cell c p)
  have hp := hp.rename (G := Process.single (Inject.insertPlus a p)) (Equiv.refl Unit) (fun _ => rfl)
  have ht := (work_arithmetic hw).away a
  have hc := (hp.start he).pre (couple_correct ht c (block_inputs x a p))
  have hr := return_correct ((ht.narrow ha).enlarge
    (Set.subset_union_left (t := Set.range (cell c p)))) x transfer
  exact (hc.joint hr).finish (by rw [Set.union_right_comm]; exact congrArg (· ∪ _) he)

theorem return_budget (ha : a ≤ P) (h3 : 3 ≤ P) (x y : Span) (t : Word a) :
    Budget P (51*a+1) (returnTape x y t) :=
  (((swap_words_budget _ _ a).append (meter_budget ha _ t)).append
    (bump_budget _ _ h3)).enlarge (by omega)

theorem plus_budget (a : ℕ) : Budget P (2*a) (plusTape a) :=
  ((Budget.clear (word transfer a) (List.finRange a)).append
    (spread_budget transfer a)).enlarge (by rw [List.length_finRange]; omega)

theorem block_budget (ha : a ≤ p) (hp : p ≤ P) (h3 : 3 ≤ P) (x : Span) (c : Cell)
    (o : Pair p × Word a) : Budget P (147*p+3) (blockTape x c o) :=
  (((plus_budget a).append (couple_budget hp h3 c _ _ o.1)).append
    (return_budget (ha.trans hp) h3 _ _ o.2)).enlarge (by omega)

end LinearQFT.Assembly
