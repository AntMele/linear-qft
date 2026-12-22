import HexagonV2.Lookup.Layers

/-!
# Batcher's network with explicit layers

The two halves run the same list of layers side by side. Reversing
the second half produces the bitonic input required by the merge.
A single high bit in the key places every blank after the live rows.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

variable {key : Cell A → Word q}

theorem merge_layers (hk : LastBlank key)
    (hc : Computes (cmp key) b b) (k : ℕ) (hn : n = 2^k) :
    ∃ ls : Layers A n b, ls.length = k ∧
      ∀ x : Table A n, Bitonic (countKey key x) → Monotone (countKey key (execute ls x)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    exact ⟨[],rfl,fun _ _ _ _ _ => le_of_eq (congrArg _ (Subsingleton.elim _ _))⟩
  | succ k ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    obtain ⟨ls,hl,hs⟩ := ih rfl
    refine ⟨comparing hk hc _ :: ls.map Layer.twice,by simp [hl],?_⟩
    intro x hx
    obtain ⟨hL,hR,hm⟩ := split_order hx
    rw [execute_cons,execute_twice]
    exact ordered_join hm (execute_perm ls _) (execute_perm ls _) (hs _ hL) (hs _ hR)

theorem sort_layers (hk : LastBlank key)
    (hc : Computes (cmp key) b b) (hb : 10*(width A+1) ≤ b) (k : ℕ) (hn : n = 2^k) :
    ∃ ls : Layers A n b, ls.length ≤ (k+1)^2 ∧
      ∀ x : Table A n, Monotone (countKey key (execute ls x)) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at hn
    subst n
    exact ⟨[],by simp,fun _ _ _ _ => le_of_eq (congrArg _ (Subsingleton.elim _ _))⟩
  | succ k ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    obtain ⟨ls,hl,hs⟩ := ih rfl
    obtain ⟨rs,hr,ht⟩ := merge_layers hk hc (k+1)
      (by rw [pow_succ,mul_two] : 2^k + 2^k = 2^(k+1))
    refine ⟨ls.map Layer.twice ++ reflectRight A _ hb :: rs,?_,?_⟩
    · simp only [List.length_append,List.length_cons,List.length_map,hr]
      nlinarith
    intro x
    rw [execute_append,execute_cons,execute_twice]
    apply ht
    apply Voting.Sort.peak
    · simpa only [countKey,reflectRight,Function.comp_apply,splice_L] using hs (x ∘ L)
    · simp only [countKey,reflectRight,Function.comp_apply,splice_R]
      intro i j h
      exact hs (x ∘ R) (show j.rev ≤ i.rev by simpa using h)

def blankTag (b : Bool) : Word 1 := if b then 0 else 1

def markedKey (f : A → Word q) (x : Cell A) : Word (1+q) :=
  joinWord (blankTag x.1) (f x.2)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem marked_value (f : A → Word q) (x : Cell A) (hx : x.1 = true) :
    (markedKey f x).val = (f x.2).val := by simp [markedKey,blankTag,hx]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem last_blank (f : A → Word q) : LastBlank (markedKey f) := by
  intro x y hx hy
  rw [marked_value _ _ hx]
  have h := ZMod.val_lt (f x.2)
  have he : (1 : Word 1).val = 1 := by decide
  simp only [markedKey,blankTag,hy,Bool.false_eq_true,if_false]
  simp [he]
  omega

theorem network (K : ℕ) :
    ∃ c : ℕ, ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A] {q k u : ℕ}
      (f : A → Word q), width A ≤ u → q ≤ u →
      Computes f (K*(u+1)) (K*(u+1)) →
      ∃ ls : Layers A (2^k) (c*(u+1)), ls.length ≤ (k+1)^2 ∧
        ∀ x : Table A (2^k), Monotone (countKey (markedKey f) (execute ls x)) := by
  obtain ⟨c,hc⟩ := cmp_cost
  obtain ⟨b,hb⟩ := Local.of_fun blankTag
  refine ⟨2*(K+b+c)+10,fun A _ _ _ q k u f ha hq hf => ?_⟩
  have hh : Computes (markedKey f) (b+K*(u+1)) (b+K*(u+1)) :=
    ((hb.tensor hf).output (Wiring.join 1 q)).mono le_rfl (by omega)
  have hp := hc _ (u:=u+1) _ (by simp [Cell]; omega) (by omega) hh
  exact sort_layers (last_blank f) (hp.mono (by ring_nf; omega) (by ring_nf; omega))
    (by ring_nf; omega) k rfl

end HexagonV2.Lookup
