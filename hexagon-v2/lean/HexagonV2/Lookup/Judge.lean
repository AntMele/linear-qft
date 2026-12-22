import HexagonV2.Lookup.Scope

/-!
# Physical comparisons between adjacent reports

Each actual layer acts on a separate guessed input. A single
equality test checks all the predicted outputs against the next
reports, and a second checks the tree flags.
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

theorem row_pick (A : Type) [Reg A] (i : I) : Pick (fun x : I → A => x i) :=
  ⟨⟨fun p => Sum.inl (i,p),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩,fun _ _ => rfl⟩

omit [Fintype A] [DecidableEq A] in
theorem scope_table (m n : ℕ) (ha : width A ≤ u) :
    width (Table A n) ≤ 1*scope m n u := by
  rw [width_table,one_mul]
  exact (Nat.mul_le_mul_left n (Nat.add_le_add_right ha 1)).trans (scope_slots _ _ _)

theorem judge_cost (c r : ℕ) :
    ∃ d : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {n u : ℕ}
      (G : Guess A n u c) (ls : Layers A n (r*(u+1))), 0 < n → width A ≤ u →
      Scale (scope ls.length n u) (u+1) →
      Cost (scope ls.length n u) (u+1) d (judge G ls) := by
  obtain ⟨t,ht⟩ := threshold_cost
  obtain ⟨a,ha⟩ := Local.combine
  refine ⟨?d,fun A _ _ _ n u G ls hn hw hs => ?_⟩
  swap
  let W := Trial G ls.length
  let V := Fin (ls.length+1) → Bool
  let X := Table A n
  let Y := States A n ls.length
  have hx := scope_table ls.length n hw
  have hy := scope_width ls.length n hw
  have hv : width V ≤ 1*scope ls.length n u := by
    rw [width_array,width_bool,mul_one,Fintype.card_fin,one_mul]
    exact scope_rows hn _ _
  have tx := (Cost.copy hs hx).onFirst (Report G ls.length)
  have ty := ((Cost.copy hs hy).onFirst (V × W)).onSecond X
  have tv := (((Cost.copy hs hv).onFirst W).onSecond Y).onSecond X
  have tw := (((Cost.copy hs (trial_width G ls.length)).onSecond V).onSecond Y).onSecond X
  have hl := ((Cost.pick hs (row_pick X (Fin.last ls.length)) hx).onFirst (V × W)).onSecond X
  have hL := ((tx.fork ty).seq (advance_cost ls hw) |>.fork ty).seq (Cost.eq hs ht hy)
  have hR := (tv.fork (Cost.const hs _ (fun _ => true) hv)).seq (Cost.eq hs ht hv)
  have ok := (hL.fork hR).seq (Cost.single hs ha)
  exact hl.fork (ok.fork tw)

end HexagonV2.Lookup
