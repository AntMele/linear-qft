import LinearQFT.Assembly.Reverse
import LinearQFT.Assembly.Stream

/-!
Reverse each block and then the whole data register. This reverses
the block order while preserving the order of the bits in each block,
including a shorter last block.
-/

namespace LinearQFT.Assembly
open Circuit Blocks

variable {a q b n L i P : ℕ} {S : Set Wire}

theorem bit_low (x : Word a) (y : Word q) (h : i < q) :
    bit (joinWord x y) i = bit y i := by
  unfold bit
  rw [← join_low x y,Nat.testBit_mod_two_pow]
  simp [h]

theorem bit_high_join (x : Word a) (y : Word q) (h : q ≤ i) :
    bit (joinWord x y) i = bit x (i-q) := by
  unfold bit
  rw [← join_high x y,Nat.testBit_div_two_pow,Nat.sub_add_cancel h]

theorem bit_out (x : Word a) (y : Word q) (i : ℕ) :
    bit (packOut a q (x,y)) i = bit (joinWord y x) i := by
  simp [bit]

theorem bit_rev (x : Word a) (h : i < a) :
    bit (reflected x) i = bit x (a-1-i) := by
  have he := reflected_bit x ⟨i,h⟩
  rw [at_word,at_word,rev_val] at he
  exact he

theorem reflected_out (x : Word a) (y : Word q) :
    reflected (packOut a q (x,y)) = joinWord (reflected x) (reflected y) := by
  apply bit_ext
  intro i
  change Fin (a+q) at i
  rw [at_word,at_word,bit_rev _ i.isLt,bit_out]
  by_cases hi : i.val < q
  · rw [bit_low _ _ hi,bit_rev _ hi,bit_high_join _ _ (by omega)]
    congr 1; omega
  · rw [bit_high_join _ _ (by omega : q ≤ i.val),bit_rev _ (by omega),bit_low _ _ (by omega)]
    congr 1; omega

def localReversals (x : Span) : {n L : ℕ} → Layout b n L → Tape
  | a,_,.last .. => reverseWord x a
  | _,_,.more (q := q) _ s => reverseWord (x.drop q) b ++ localReversals x s

def routingTape (x : Span) (s : Layout b n L) := localReversals x s ++ reverseWord x n

theorem local_correct (x : Span) (s : Layout b n L) :
    Rev S (word x n) (fun z => reflected (s.routing z)) (localReversals x s) := by
  induction s with
  | last => exact reverse_correct _ _
  | @more q l hb t ih =>
    have hh := ((reverse_correct (S := S) (x.drop q) b).left (word x q)).seq
      (ih.right (word (x.drop q) b))
    apply (hh.view (View.join x b q).symm).change
    intro z
    let u := (joinEquiv b q).symm z
    exact (reflected_out u.1 (t.routing u.2)).symm

theorem routing_correct (x : Span) (s : Layout b n L) :
    Emit S (word x n) (perm s.routing) (routingTape x s) :=
  ((local_correct x s).seq (reverse_correct x n)).permute (fun _ => reflect_twice _)

theorem local_budget (x : Span) (s : Layout b n L) :
    Budget P (3*(n/2)) (localReversals x s) := by
  induction s with
  | last => exact reverse_budget _ _
  | more _ _ ih => exact ((reverse_budget _ _).append ih).enlarge (by omega)

theorem routing_budget (x : Span) (s : Layout b n L) : Budget P (3*n) (routingTape x s) :=
  ((local_budget x s).append (reverse_budget x n)).enlarge (by omega)

end LinearQFT.Assembly
