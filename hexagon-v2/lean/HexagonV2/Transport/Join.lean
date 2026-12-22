import HexagonV2.Transport.Lower

/-!
# Splitting the ranks on return

For each odd multiplicity we leave one copy at its largest rank. Each
child contributes two adjacent ranks. Their label sums are exactly the
sum over all requested ranks.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

def cat (x : Fin m → I) (y : Fin n → I) : Fin (m+n) → I :=
  fun i => Sum.elim x y (finSumFinEquiv.symm i)

def catEquiv (m n : ℕ) (I : Type) :
    ((Fin m → I) × (Fin n → I)) ≃ (Fin (m+n) → I) where
  toFun z := cat z.1 z.2
  invFun z := (fun i => z (finSumFinEquiv (.inl i)),fun i => z (finSumFinEquiv (.inr i)))
  left_inv z := by simp [cat]
  right_inv z := by
    funext j
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
    cases i <;> simp [cat]

theorem cat_layout (m n : ℕ) (A : Type) [Reg A] :
    Wiring (catEquiv m n A) := by
  rintro ⟨i,t⟩
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl i =>
    refine ⟨Sum.inl (i,t),fun x => ?_⟩
    change atBit (cat x.1 x.2 _ ) t = atBit (x.1 i) t
    simp [cat]
  | inr i =>
    refine ⟨Sum.inr (i,t),fun x => ?_⟩
    change atBit (cat x.1 x.2 _ ) t = atBit (x.2 i) t
    simp [cat]

omit [Fintype I] [DecidableEq I] in
theorem cat_sum {T : Type} [AddCommMonoid T] (x : Fin m → I) (y : Fin n → I) (f : I → T) :
    (∑ j, f (cat x y j)) = (∑ i, f (x i)) + ∑ j, f (y j) := by
  rw [← Equiv.sum_comp finSumFinEquiv,Fintype.sum_sum_type]
  simp [cat]

theorem cat_card (x : Marks m) (y : Marks n) :
    (support (cat x y)).card = (support x).card + (support y).card := by
  simpa [support] using cat_sum x y (fun b => if b then 1 else (0:ℕ))

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem cat_map (x : Fin m → I) (y : Fin n → I) (f : I → J) :
    (fun j => f (cat x y j)) = cat (fun i => f (x i)) (fun j => f (y j)) := by
  funext j
  unfold cat
  cases finSumFinEquiv.symm j <;> rfl

open Replicate (pairs pairs_val twice split_sum)

def odd (x : Counts m p) : Marks m := fun i => bit (x i) 0

def saved (x : Counts m p) : Labels m m p :=
  fun i => if odd x i then some (twice (pairs (x i)) false,i) else none

def double (b : Bool) (v : Labels m n p) : Labels m n p :=
  fun i => (v i).map (fun z => (twice z.1 b,z.2))

def merge (x : Counts m p) (v : Labels m n p) : Labels m (m+(n+n)) p :=
  cat (saved x) (cat (double false v) (double true v))

theorem twice_cast (p r : ℕ) (b : Bool) :
    twice (r : Word p) b = ↑(2*r+b.toNat) := by
  simp only [twice,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]

theorem merge_requested {x : Counts m p} {v : Labels m n p} (h : Requested (pairsOf x) v) :
    Requested x (merge x v) := by
  intro T _ f
  have hh (b : Bool) : (∑ j, ((double b v j).map f).getD 0) =
      ∑ i, ∑ r ∈ range ((x i).val/2), f (↑(2*r+b.toNat),i) := by
    let g : Word p × Fin m → T := fun z => f (twice z.1 b,z.2)
    trans ∑ j, ((v j).map g).getD 0
    · refine sum_congr rfl fun j _ => ?_
      cases e : v j <;> simp [e,double,g]
    rw [h g]
    simp only [g,pairsOf,pairs_val,twice_cast]
  let F := fun t : Option (Word p × Fin m) => (t.map f).getD 0
  have h₁ := cat_sum (saved x) (cat (double false v) (double true v)) F
  have h₂ := cat_sum (double false v) (double true v) F
  dsimp only [F] at h₁ h₂
  rw [merge,h₁,h₂,hh,hh,← add_assoc,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [split_sum (fun r => f ((r:Word p),i)) (x i).val]
  simp [saved,odd,twice,pairs_val,bit,Nat.testBit_zero]
  split <;> simp

def vacant (m p : ℕ) : Labels m 0 p := fun _ => none

theorem vacant_requested {x : Counts m p} (h : total x ≤ 1) :
    Requested (pairsOf x) (vacant m p) := by
  intro T _ f
  rw [Fintype.sum_empty]
  symm
  apply sum_eq_zero
  intro i hi
  have hx := (single_le_sum (f:=fun i => (x i).val) (fun _ _ => Nat.zero_le _) hi).trans h
  simp [pairsOf,pairs_val,show (x i).val / 2 = 0 by omega]

end HexagonV2.Transport
