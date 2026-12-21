import UnitaryQFT.Order.Merge

/-! Sort the halves in opposite directions and merge. The number of comparisons per row grows quadratically with the logarithm of the row count. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}

open Voting.Sort
variable {key : A → Word q} {r : Read A (Word q)}


@[inline] def Routine.weaken {cond : (Fin n → ℕ) → Prop}
    (c : Routine key n k cond) (h : k ≤ b) : Routine key n b cond :=
  ⟨c.act,c.code.weaken h,c.perm,c.ordered⟩

@[inline] def mergeAll (e : Pos A ≃ Fin a) (h : Reads r key) (u : ℕ)
    (hn : n = 2^u) : Routine key n (n*(u+1)*mergePrice q a) Bitonic := by
  induction u generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    exact trivialStage e key _ (by unfold mergePrice;omega)
  | succ u ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    exact (mergeStep e h (ih rfl)).weaken (by ring_nf;omega)

abbrev Ordered (key : A → Word q) (n k : ℕ) :=
  Routine key n k (fun _ => True)

@[inline] def sortStep (e : Pos A ≃ Fin a) (c : Ordered key n k)
    (d : Routine key (n+n) b Bitonic) :
    Ordered key (n+n) (2*k+37*n*a+b) where
  act x := d.act (splice (c.act (x ∘ L)) (c.act (x ∘ R) ∘ Fin.rev))
  code := by
    let s := c.code.thenDo (arr e _) (shuffle e (Fin.rev : Fin n → Fin n))
    refine ((halves e c.code s).thenDo (arr e _) d.code).weaken ?_
    ring_nf;omega
  perm x := by
    have hr : Permutes (c.act (x ∘ R)) (c.act (x ∘ R) ∘ Fin.rev) :=
      ⟨Fin.revPerm,fun _ => rfl⟩
    exact (join_perm x (c.perm _) ((c.perm _).trans hr)).trans (d.perm _)
  ordered x _ := by
    apply d.ordered
    apply Voting.Sort.peak
    · simp only [countKey,splice_L]
      exact c.ordered _ trivial
    · simp only [countKey,splice_R,Function.comp_apply]
      intro i j h
      exact c.ordered (x ∘ R) trivial (show j.rev ≤ i.rev by simpa using h)

@[inline] def sortAll (e : Pos A ≃ Fin a) (h : Reads r key) (u : ℕ)
    (hn : n = 2^u) : Ordered key n (n*(u+1)^2*mergePrice q a) := by
  induction u generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    exact trivialStage e key _ (by unfold mergePrice;norm_num;omega)
  | succ u ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    let m := mergeAll e h (u+1) (by rw [pow_succ,mul_two] : 2^u+2^u = 2^(u+1))
    exact (sortStep e (ih rfl) m).weaken (by unfold mergePrice;ring_nf;omega)

theorem sort_bound (e : Pos A ≃ Fin a) (h : Reads r key) (u : ℕ) (hn : n = 2^u) :
    let c := sortAll e h u hn
    (∀ x, Permutes x (c.act x) ∧ Monotone (countKey key (c.act x))) ∧
      c.code.plan.Cost (n*(u+1)^2*(50100*(q+a+1))) := by
  let c := sortAll e h u hn
  exact ⟨fun x => ⟨c.perm x,c.ordered x trivial⟩,
    c.code.cost.mono (Nat.mul_le_mul_left _ (by unfold mergePrice price;omega))⟩

end Order

end UnitaryQFT.Preprocessing.Wired
