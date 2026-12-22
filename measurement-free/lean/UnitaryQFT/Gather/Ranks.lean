import UnitaryQFT.Gather.Move

/-! The odd slot carries the last rank. The other ranks occur in consecutive pairs, with the smaller rank first. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


abbrev Width (m n : ℕ) := m+(n+n)

def place (v : Fin m ⊕ Fin n ⊕ Fin n) : Fin (Width m n) :=
  finSumFinEquiv ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv) v)

theorem place_inj : Function.Injective (place (m:=m) (n:=n)) :=
  finSumFinEquiv.injective.comp (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).injective

def side (i : Fin n) (b : Bool) : Fin n ⊕ Fin n :=
  if b then .inr i else .inl i

theorem side_inj {i j : Fin n} {a b : Bool} (h : side i a = side j b) :
    i = j ∧ a = b := by
  cases a <;> cases b <;> simp_all [side]

def turn (j : ℕ) := decide (j%2 = 1)

def atRank (x : Data m p A) (tag : Fin m → ℕ → Fin n) (i : Fin m) (j : ℕ) :
    Fin (Width m n) :=
  place (if j/2 < amount x i/2 then .inr (side (tag i (j/2)) (turn j)) else .inl i)

theorem odd_iff (x : Data m p A) (i : Fin m) :
    (oddRows x).1 i = true ↔ amount x i%2 = 1 := by
  cases h : x.1 i <;> simp [amount,h,oddRows,bit,Nat.testBit_zero]

theorem odd_value (x : Data m p A) (i : Fin m) (hi : amount x i%2 = 1) :
    (oddRows x).2 i = (((2*(amount x i/2):ℕ):Word p),(x.2 i).2) := by
  cases h : x.1 i
  · simp [amount,h] at hi
  · simp [oddRows,twice,amount,h]

theorem last_pair (x : Data m p A) (y : Data n p A) (i : Fin m) :
    (combine x y).1 (place (.inl i)) = (oddRows x).1 i ∧
    (combine x y).2 (place (.inl i)) = (oddRows x).2 i := by
  simp [combine,append,place]

theorem first_pair (x : Data m p A) (y : Data n p A) (i : Fin n) (b : Bool) :
    (combine x y).1 (place (.inr (side i b))) = y.1 i ∧
    (combine x y).2 (place (.inr (side i b))) =
      (twice (y.2 i).1 b,(y.2 i).2) := by
  cases b <;> simp [combine,append,place,side,duplicate]
  rw [show i.addNat n = finSumFinEquiv (.inr (α:=Fin n) i) from (by ext; simp [Nat.add_comm]),
    Equiv.symm_apply_apply]
  exact ⟨rfl,rfl⟩

theorem distinct {tag : Fin m → ℕ → Fin n} (g : Maps (downs x) y tag)
    (i : Fin m) (j : ℕ) (i' : Fin m) (j' : ℕ)
    (hj : j < amount x i) (hj' : j' < amount x i')
    (he : atRank x tag i j = atRank x tag i' j') : i = i' ∧ j = j' := by
  replace he := place_inj he
  split at he <;> split at he
  · obtain ⟨ha,hb⟩ := side_inj (Sum.inr.inj he)
    obtain ⟨hc,hd⟩ := g.distinct i _ i' _ (by rw [half_amount];assumption)
      (by rw [half_amount];assumption) ha
    simp [turn] at hb
    exact ⟨hc,by omega⟩
  · contradiction
  · contradiction
  · replace he := Sum.inl.inj he
    subst i'; exact ⟨rfl,by omega⟩

theorem next_rank {tag : Fin m → ℕ → Fin n} (g : Maps (downs x) y tag) :
    Maps x (combine x y) (atRank x tag) := by
  refine ⟨fun i j hj => ?_,fun i j hj => ?_,distinct g⟩
  · unfold atRank
    split
    · rw [(first_pair ..).1]
      exact g.live i _ (by rw [half_amount];assumption)
    · rw [(last_pair ..).1,odd_iff];omega
  · unfold atRank
    split
    · rw [(first_pair ..).2,g.read _ _ (by rw [half_amount];assumption)]
      have hl : j/2 < 2^p := by
        have := ZMod.val_lt (x.2 i).1
        unfold amount at hj
        split at hj <;> omega
      have ha : 2*(j/2)+(turn j).toNat = j := by
        unfold turn
        by_cases he : j%2 = 1 <;> simp [he] <;> omega
      simp [twice,ZMod.val_natCast,Nat.mod_eq_of_lt hl,ha,downs]
    · rw [(last_pair ..).2,odd_value _ _ (by omega),show 2*(amount x i/2) = j by omega]

end Gather

end UnitaryQFT.Preprocessing.Wired
