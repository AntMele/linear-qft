import HexagonV2.Lookup.Weights

/-!
# Sorting the copies by block and rank

The original requests use the block number as their key. The copies
include their rank as the low bits of the key, so their sorted order
is fixed independently of the payloads they will serve.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- The extra word distinguishes the copies of one block. -/
abbrev Tagged (q p : ℕ) (A : Type) (n : ℕ) := Requests q (Word p × A) n

def readKey (x : Word q × A) := x.1

def rankKey (x : Word q × Word p × A) := joinWord x.1 x.2.1

def strip (x : Cell (Word q × Word p × A)) : Cell (Word q × A) :=
  (x.1,x.2.1,x.2.2.2)

abbrev SimpleSort (A : Type) [Reg A] [DecidableEq A] (q n u c : ℕ) :=
  Sorter _ (readKey (q:=q) (A:=A)) n u c

abbrev RankSort (A : Type) [Reg A] [DecidableEq A] (q p n u c : ℕ) :=
  Sorter _ (rankKey (q:=q) (p:=p) (A:=A)) n u c

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem code_key (x : Cell (Word q × A)) :
    code x = min (2^q) (markedKey readKey x).val := by
  have he : (1 : Word 1).val = 1 := by decide
  have ht := ZMod.val_lt x.2.1
  cases h : x.1 <;> simp [code,markedKey,blankTag,readKey,h,he,ht.le]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem code_rank (x : Cell (Word q × Word p × A)) :
    code (strip x) = min (2^q) ((markedKey rankKey x).val / 2^p) := by
  have he : (1 : Word 1).val = 1 := by decide
  have hp : 0 < 2^p := by positivity
  have ht := ZMod.val_lt x.2.1
  have hr := Nat.div_eq_of_lt (ZMod.val_lt x.2.2.1)
  cases h : x.1
  · simp [code,strip,markedKey,blankTag,h,he]
    exact (Nat.le_div_iff_mul_le hp).mpr ((pow_add 2 q p).symm.le.trans (Nat.le_add_right _ _))
  · simp [code,strip,markedKey,blankTag,rankKey,h]
    rw [add_comm,Nat.add_mul_div_right _ _ hp,hr,zero_add,min_eq_right ht.le]

omit [Fintype A] in
theorem simple_order (S : SimpleSort A q n u c) (x : Requests q A n) :
    Monotone (code ∘ S.sorted x) := by
  intro i j h
  simp only [Function.comp_apply,code_key]
  exact min_le_min le_rfl (S.ordered x h)

omit [Fintype A] in
theorem rank_order (S : RankSort A q p n u c) (x : Tagged q p A n) :
    Monotone (code ∘ strip ∘ S.sorted x) := by
  intro i j h
  simp only [Function.comp_apply,code_rank]
  exact min_le_min le_rfl (Nat.div_le_div_right (S.ordered x h))

omit [Fintype A] in
theorem sorted_keys_eq {f : A → Word q} (S : Sorter A f n u c) (x y : Table A n)
    (h : ∀ i, markedKey f (trim x i) = markedKey f (trim y i)) :
    countKey (markedKey f) (S.sorted x) = countKey (markedKey f) (S.sorted y) := by
  refine ordered_ext (m:=2^(1+q)) (S.ordered x) (S.ordered y)
    (fun _ => (ZMod.val_lt _).le) (fun _ => (ZMod.val_lt _).le) ?_
  intro t _
  let f' := fun z => if (markedKey f z).val ≤ t then 1 else 0
  apply (perm_sum (S.perm x) f').trans
  apply Eq.trans _ (perm_sum (S.perm y) f').symm
  exact sum_congr rfl fun i _ => by simp only [f',h]

omit [Fintype A] in
theorem simple_tally (S : SimpleSort A q n u c) (x : Requests q A n) :
    tally (S.sorted x) = tally x :=
  (tally_perm (S.perm x)).trans (tally_trim x)

omit [Fintype A] in
theorem rank_tally (S : RankSort A q p n u c) (x : Tagged q p A n) :
    tally (strip ∘ S.sorted x) = tally (strip ∘ x) := by
  have he (y : Tagged q p A n) : tally (strip ∘ y) = tally y := rfl
  rw [he,he,tally_perm (S.perm x),tally_trim]

end HexagonV2.Lookup
