import UnitaryQFT.Decoder.VoteLayer

/-! A representative message for each color. We choose it separately in
each first-scale bucket from its nine check bits. All choices with the
same checks give the same reports at every subsequent scale. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT LinearQFT.Circuit Finset Encoding Subword
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] (P : Partitions I)

private theorem local_cost (f : (Location → Bool) → Bool) : Computes f 300000 := by
  let T := Location → Bool
  let test (x : T) (y : T) := !(x = y ∧ f y = true)
  have hc (y : T) : Computes (fun x => test x y) (9*56+5) := by
    by_cases h : f y = true
    · have hp (j : Location) : Projection (fun x : T => x j) :=
        fun p => .inr ⟨(j,p),fun _ => rfl⟩
      have hh (j : Location) : Computes (fun x : T => decide (x j = y j)) 5 := by
        cases y j
        · simpa using (Computes.proj (hp j)).negate
        · simpa using (Computes.proj (hp j)).mono (by decide : 0 ≤ 5)
      have hd := (Computes.every (f:=fun x : T => fun j => decide (x j = y j)) hh).negate
      rw [show Fintype.card Location = 9 by simp [Location]] at hd
      convert hd using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [test,h,and_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      exact not_congr funext_iff
    · simpa [test,h] using
        (Computes.proj (Projection.const (A:=T) true)).mono (by decide : 0 ≤ 9*56+5)
  have hd := (Computes.every (f:=test) hc).negate
  have ht : Fintype.card T = 512 := by simp [T,Location]
  rw [ht] at hd
  convert hd.mono (by decide : _ ≤ 300000) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [test]

abbrev Side := Location × P.Rows

def sideChecks (X : Finset I) : Finset P.Side :=
  places fun r => pack (P.compact X r.2) r.1

theorem side_add (X E : Finset I) :
    P.sideChecks (X ∆ E) = P.sideChecks X ∆ P.sideChecks E := by
  unfold sideChecks
  rw [← places_add]
  simp only [P.compact_xor,Pi.add_apply,pack_add]
  rfl

def rowOf (c : Color) (i : I) : P.Rows := ⟨c,P.groupOf 1 c i⟩

def rowBits (X : Finset I) (r : P.Rows) (l : Location) :=
  Locate.toBit (pack (P.compact X r) l)

def chooseRow (r : P.Rows) (y : Location → Bool) :=
  if h : ∃ X, P.rowBits X r = y then h.choose else ∅

def exampleBits (x : P.Side → Bool) (c : Color) (i : I) :=
  decide (i ∈ P.chooseRow (P.rowOf c i) (fun l => x (l,P.rowOf c i)))

theorem example_cost : Computes P.exampleBits (2700000*Fintype.card I) := by
  rw [show 2700000*Fintype.card I = Fintype.card Color*(Fintype.card I * 300000) by
        rw [show Fintype.card Color = 9 by simp [Color]]; ring]
  apply Computes.assemble
  intro c
  apply Computes.assemble
  intro i
  have hp : Projection (fun x : P.Side → Bool => fun l => x (l,P.rowOf c i)) :=
    fun p => .inr ⟨((p.1,P.rowOf c i),p.2),fun _ => rfl⟩
  exact (local_cost fun y => decide (i ∈ P.chooseRow (P.rowOf c i) y)).pre hp

theorem first_eq (X : Finset I) (c : Color) (i : I) :
    P.checks (support (P.exampleBits (indicator (P.sideChecks X)) c)) 1 c i =
      P.checks X 1 c i := by
  let r := P.rowOf c i
  let Y := P.chooseRow r (P.rowBits X r)
  have hy : P.rowBits Y r = P.rowBits X r := by
    have hex : ∃ Z, P.rowBits Z r = P.rowBits X r := ⟨X,rfl⟩
    unfold Y chooseRow
    rw [dif_pos hex]
    exact hex.choose_spec
  have he : P.compact Y r = P.compact X r := by
    apply Prod.ext
    · exact Locate.bit_inj (congrFun hy (.inl ()))
    · exact funext fun j => Locate.bit_inj (congrFun hy (.inr j))
  refine Eq.trans ?_ he
  change P.checks _ 1 c i = P.checks Y 1 c i
  unfold checks
  refine sum_congr rfl fun j hj => ?_
  have hrow : P.rowOf c j = r := congrArg (Sigma.mk c) (Subtype.ext (P.same 1 c i j hj))
  have hs : (fun l => indicator (P.sideChecks X) (l,r)) = P.rowBits X r := by
    funext l
    simp [indicator,sideChecks,places,rowBits,Locate.toBit]
  simp only [support,mem_filter,mem_univ,true_and,exampleBits,decide_eq_true_eq,hrow,hs]
  rfl

theorem example_eq (D : P.Refinement) (X : Finset I) (u : ℕ) (c : Color) (i : I) :
    P.checks (support (P.exampleBits (indicator (P.sideChecks X)) c)) (u+1) c i =
      P.checks X (u+1) c i := by
  induction u generalizing i with
  | zero => exact P.first_eq X c i
  | succ u ih =>
    rw [← D.merge_eq,← D.merge_eq,Refinement.merge,Refinement.merge]
    refine sum_congr rfl fun j _ => ?_
    rw [D.merge_eq,D.merge_eq,ih]

end UnitaryQFT.Voting.Partitions
