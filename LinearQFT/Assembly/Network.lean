import LinearQFT.Assembly.Group
import LinearQFT.Tables.Time

/-!
Instructions for one pass of Figure 5. The matrix product is written
with the first edge on the left, so the controller traverses the list
in reverse. The addresses come directly from the stored edge list.
-/

namespace LinearQFT.Assembly
open Circuit Resource Factory Decoder Decoder.Graph DecodeRAM

variable {A B I J : Type} [Reg A] [Reg B] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {S : Set Wire} {P p m h d : ℕ}

theorem Rev.atPair {f : A × B → A × B} {x : I → Frame A} {y : J → Frame B} {t : Tape}
    (i : I) (j : J) (hf : Rev S (pair (x i) (y j)) f t) :
    Rev S (pair (array x) (array y)) (applyPair f i j) t := by
  have he := ((View.split x i).prod (View.split y j)).trans (View.interleave _ _ _ _)
  apply ((hf.left _).view he).change
  rintro ⟨a,b⟩
  exact Prod.ext (split_update a i _) (split_update b j _)

def edgeTape (a b : Row) (p : ℕ) (e : ℕ × ℕ) :=
  add p (a e.1).1 (b e.2).1 ++ sub p (b e.2).2 (a e.1).2

def passTape (a b : Row) (p : ℕ) (l : List (ℕ × ℕ)) :=
  l.reverse.flatMap (edgeTape a b p)

theorem add_first_correct (hk : carry ∈ S) (a b : Row) (p : ℕ) (e : Edge m h) :
    Emit S (pair (group a p m) (group b p h)) (perm (addFirst p e))
      (add p (a e.1).1 (b e.2).1) := by
  have hc := Rev.atPair (x := fun i : Fin m => cell (a i) p)
    (y := fun j : Fin h => cell (b j) p) e.1 e.2
    (((add_correct p (a e.1).1 (b e.2).1 hk).left _).view (View.interleave _ _ _ _))
  apply hc.permute
  rintro ⟨x,y⟩
  change (Function.update x e.1 (x e.1),
      Function.update y e.2 ((y e.2).1 + (x e.1).1,(y e.2).2)) = _
  rw [Function.update_eq_self]
  rfl

theorem sub_second_correct (hk : carry ∈ S) (a b : Row) (p : ℕ) (e : Edge m h) :
    Emit S (pair (group a p m) (group b p h)) (perm (subSecond p e))
      (sub p (b e.2).2 (a e.1).2) := by
  have hc := Rev.atPair (x := fun i : Fin m => cell (a i) p)
    (y := fun j : Fin h => cell (b j) p) e.1 e.2
    ((((sub_correct p (b e.2).2 (a e.1).2 hk).view (View.comm _ _)).right _).view
      (View.interleave _ _ _ _))
  apply hc.permute
  rintro ⟨x,y⟩
  change (Function.update x e.1 ((x e.1).1, (x e.1).2 - (y e.2).2),
    Function.update y e.2 (y e.2)) = _
  rw [Function.update_eq_self]
  rfl

theorem pass_correct (hk : carry ∈ S) (a b : Row) (p : ℕ) (l : List (Edge m h)) :
    Emit S (pair (group a p m) (group b p h)) (network p l)
      (passTape a b p (l.map pairIndex)) := by
  induction l with
  | nil => exact .skip
  | cons e l ih =>
    rw [network,passTape,List.map_cons,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
    exact ih.seq ((add_first_correct hk a b p e).seq (sub_second_correct hk a b p e))

theorem listing_correct (hk : carry ∈ S) (a b : Row) (p : ℕ) {G : Graph m h}
    {l : List (ℕ × ℕ)} (hl : l = G.interactions.map pairIndex) :
    Emit S (pair (group a p m) (group b p h)) (network p G.interactions) (passTape a b p l) := by
  subst l
  exact pass_correct hk a b p _

theorem pass_budget (h3 : 3 ≤ P) (a b : Row) (p : ℕ) (l : List (ℕ × ℕ)) :
    Budget P (l.length*(84*p+2)) (passTape a b p l) := by
  have hh (e : ℕ × ℕ) (_ : e ∈ l.reverse) : Budget P (84*p+2) (edgeTape a b p e) :=
    ((Budget.add _ _ p h3).append (Budget.sub _ _ p h3)).enlarge (by omega)
  simpa only [List.length_reverse] using Budget.loop hh

end LinearQFT.Assembly
