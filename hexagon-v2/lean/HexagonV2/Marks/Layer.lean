import HexagonV2.Marks.Cylinder
import HexagonV2.Scan.Indices
import HexagonV2.Arithmetic.Test

/-!
# Decoding sparse subsets

A live parent reads two fresh bits to choose its live children.
We reject a live parent with two dead children. A dead parent
reads no bits and makes both children dead.
-/

noncomputable section
namespace HexagonV2.Marks
open LinearQFT LinearQFT.Circuit Finset

variable {A B C I J : Type} [Reg A] [Reg B] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t : ℕ}

open HexagonV2.Physical HexagonV2.Scan

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Leaves (n : ℕ) := Fin n → Bool
abbrev Pair := Bool × Bool
abbrev Tokens (n : ℕ) := Fin n → Pair

def parent (v : Pair) : Bool := v.1 || v.2

def step (z : Bool × Pair) : Pair × Pair × Pair :=
  (if z.1 then z.2 else (false,false),pin z.1 Pair,pin (z.1 && !parent z.2) Pair)

def up (x : Leaves (n*2)) : Leaves n := fun i => parent (pairs n Bool x i)

def live (x : Leaves n) : Bool := decide (∃ i, x i = true)

theorem live_up (x : Leaves (n*2)) : live (up x) = live x := by
  simp only [live,up,parent,decide_eq_decide,Bool.or_eq_true]
  constructor
  · rintro ⟨i,h|h⟩
    · exact ⟨even i,h⟩
    · exact ⟨odd i,h⟩
  · rintro ⟨i,hi⟩
    apply cases_pair (P:=fun i => x i = true → ∃ j,
      (pairs n Bool x j).1 = true ∨ (pairs n Bool x j).2 = true) _ _ i hi
    · exact fun j h => ⟨j,Or.inl h⟩
    · exact fun j h => ⟨j,Or.inr h⟩

theorem price_wiring {e : A ≃ B} (he : Wiring e) (x : A) : price (e x) = price x := by
  choose f hf using he
  have hi : Function.Injective f := by
    intro i j h
    by_contra hn
    let y := (Reg.enc (A:=B)).symm (fun k => decide (k=i))
    have hj : atBit y i = atBit y j := by
      simpa only [Equiv.apply_symm_apply] using
        (hf i (e.symm y)).trans ((congrArg (atBit (e.symm y)) h).trans (hf j (e.symm y)).symm)
    simp [y,atBit,Ne.symm hn] at hj
  let E := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hi,eq_width e.symm⟩)
  unfold price
  exact Fintype.sum_equiv E _ _ fun i => by rw [hf]; rfl

theorem price_up (x : Leaves (n*2)) : price (up x) ≤ price x := by
  conv_rhs => rw [← price_wiring (pairs_layout n Bool) x]
  rw [price_array,price_array]
  apply sum_le_sum
  intro i _
  simp only [up,parent,price_prod,price_bool]
  cases (pairs n Bool x i).1 <;> cases (pairs n Bool x i).2 <;> decide

def maskLayer (v : Leaves n) : Tokens n := fun i => pin (v i) Pair

theorem price_layer (v : Leaves n) : price (maskLayer v) = 2*price v := by
  rw [price_array,price_array,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [maskLayer,price_pin,price_bool]
  by_cases h : v i = true <;> simp [h,Pair]

def extend (z : Leaves n × Tokens n) : Leaves (n*2) × Tokens n × Tokens n :=
  let v := fun i => step (z.1 i,z.2 i)
  ((pairs n Bool).symm (fun i => (v i).1),fun i => (v i).2.1,fun i => (v i).2.2)

private theorem local_correct (b : Bool) (x z : Pair) :
    ((step (b,z)).1=x ∧ (step (b,z)).2.2 = zeros Pair) ↔
      b=parent x ∧ Fits (pin (parent x) Pair) x z := by
  rw [fits_pin]
  rcases x with ⟨_ | _,_ | _⟩ <;> rcases z with ⟨_ | _,_ | _⟩ <;> cases b <;> decide

theorem extend_valid (x : Leaves (n*2)) (v : Leaves n) (z : Tokens n) :
    ((extend (v,z)).1 = x ∧ (extend (v,z)).2.2 = zeros (Tokens n)) ↔
      v=up x ∧ Fits (maskLayer (up x)) (pairs n Bool x) z := by
  unfold extend
  dsimp only
  rw [Equiv.symm_apply_eq,funext_iff,funext_iff,funext_iff (f:=v),fits_array]
  simp only [zeros_array,← forall_and,local_correct]
  rfl

theorem extend_mask (v : Leaves n) (z : Tokens n) :
    (extend (v,z)).2.1 = maskLayer v := rfl

theorem extend_cost : ∃ c, ∀ n : ℕ, Computes (extend (n:=n)) (n*c) c := by
  obtain ⟨c,hc⟩ := Local.of_fun step
  refine ⟨c,fun n => ?_⟩
  have hw := (split_layout (Fin n) Pair (Pair × Pair)).trans
    ((pairs_layout n Bool).symm.prod (split_layout (Fin n) Pair Pair))
  simpa only [Fintype.card_fin] using
    ((hc.rows (Fin n)).input (split_layout _ _ _).symm).output hw

end HexagonV2.Marks
