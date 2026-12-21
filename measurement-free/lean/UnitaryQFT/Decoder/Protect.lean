import UnitaryQFT.Decoder.Code
import UnitaryQFT.Decoder.Marginal

/-! Systematic encoding by groups. The recursive code protects the
concatenation of all checks. Once these have been recovered, a single
successful row event suffices for every message in that row. -/
noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff

variable {I R Y : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
    [Fintype Y] [DecidableEq Y] {k g : ℕ}

namespace Protection

def row (X : Finset (Fin g × I)) (j : Fin g) : Finset I :=
  univ.filter (fun i => (j,i) ∈ X)

def joinRows (X : Fin g → Finset I) : Finset (Fin g × I) :=
  univ.filter (fun p => p.2 ∈ X p.1)

theorem row_add (X E : Finset (Fin g × I)) (j : Fin g) :
    row (X ∆ E) j = row X j ∆ row E j := by
  ext i
  simp [row,mem_symmDiff]

theorem row_join (X : Fin g → Finset I) (j : Fin g) : row (joinRows X) j = X j := by
  ext i
  simp [row,joinRows]

def side (H : Checks k I R) (X : Finset (Fin g × I)) : Finset (Fin g × R) :=
  joinRows fun j => H.enc (row X j)

theorem side_add (H : Checks k I R) (X E : Finset (Fin g × I)) :
    side H (X ∆ E) = side H X ∆ side H E := by
  ext ⟨j,r⟩
  simp [side,joinRows,row_add,H.linear,mem_symmDiff]

def enc (H : Checks k I R) (C : Code k (Fin g × R) Y)
    (X : Finset (Fin g × I)) : Finset ((Fin g × I) ⊕ Y) :=
  X.disjSum (C.enc (side H X))

def dec (H : Checks k I R) (C : Code k (Fin g × R) Y)
    (Z : Finset ((Fin g × I) ⊕ Y)) : Finset (Fin g × I) :=
  let checks := C.dec (univ.filter fun y => Sum.inr y ∈ Z)
  joinRows fun j => H.dec (row checks j) (univ.filter fun i => Sum.inl (j,i) ∈ Z)

def groupAt (j : Fin g) : I ↪ ((Fin g × I) ⊕ Y) :=
  ⟨fun i => .inl (j,i),fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

theorem success (H : Checks k I R) (C : Code k (Fin g × R) Y)
    (e : ((Fin g × I) ⊕ Y) → Bool)
    (hc : ∀ S, C.dec (C.enc S ∆ support (e ∘ Sum.inr)) = S)
    (hr : ∀ j X, H.dec (H.enc X) (X ∆ support (e ∘ groupAt j)) = X)
    (X : Finset (Fin g × I)) : dec H C (enc H C X ∆ support e) = X := by
  have hside : (univ.filter fun y => Sum.inr y ∈ enc H C X ∆ support e) =
      C.enc (side H X) ∆ support (e ∘ Sum.inr) := by
    ext y
    simp [enc,support,mem_symmDiff]
  have hrow (j : Fin g) : (univ.filter fun i => Sum.inl (j,i) ∈ enc H C X ∆ support e) =
      row X j ∆ support (e ∘ groupAt j) := by
    ext i
    simp [enc,row,support,groupAt,mem_symmDiff]
  unfold dec
  rw [hside,hc]
  ext ⟨j,i⟩
  simp only [joinRows,mem_filter,mem_univ,true_and,hrow]
  rw [side,row_join,hr]
  simp [row]

end Protection

open Protection

def protectedCode (H : Checks k I R) (C : Code k (Fin g × R) Y) :
    Code k (Fin g × I) ((Fin g × I) ⊕ Y) := by
  refine ⟨Function.Embedding.inl,enc H C,dec H C,fun _ _ => inl_mem_disjSum,?_,?_⟩
  · intro X E
    ext i
    cases i <;> simp [enc,side_add,C.linear,mem_symmDiff]
  intro P hp
  let codeFail (f : Y → Bool) := ∃ S, C.dec (C.enc S ∆ support f) ≠ S
  let rowFail (f : I → Bool) := ∃ X, H.dec (H.enc X) (X ∆ support f) ≠ X
  let bad (j : Fin g) (e : ((Fin g × I) ⊕ Y) → Bool) := rowFail (e ∘ groupAt j)
  have hc : (independent P).prob (fun e => codeFail (e ∘ Sum.inr)) ≤
      (Fintype.card Y : ℝ) / (k:ℝ)^8 := by
    exact (selected_prob P Function.Embedding.inr codeFail).le.trans
      (C.failure _ (fun y => hp (.inr y)))
  have hr (j : Fin g) : (independent P).prob (bad j) ≤
      (Fintype.card I : ℝ) / (k:ℝ)^8 := by
    unfold bad
    rw [selected_prob P (groupAt j) rowFail]
    exact H.failure _ (fun i => hp (.inl (j,i)))
  calc
    _ ≤ (independent P).prob (fun e => codeFail (e ∘ Sum.inr) ∨ ∃ j, bad j e) := by
      apply Law.prob_mono
      rintro e ⟨X,hX⟩
      by_contra h
      simp only [codeFail,bad,rowFail,not_or,not_exists,not_not] at h
      exact hX (success H C e h.1 h.2 X)
    _ ≤ _ := Law.union_two _ _ _
    _ ≤ (Fintype.card Y : ℝ) / (k:ℝ)^8 + ∑ _ : Fin g, (Fintype.card I : ℝ) / (k:ℝ)^8 :=
      add_le_add hc ((Law.union _ bad).trans (sum_le_sum fun j _ => hr j))
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_sum,Fintype.card_prod]
      push_cast
      ring

theorem protect (H : Checks k I R) (C : Code k (Fin g × R) Y) :
    Nonempty (Code k (Fin g × I) ((Fin g × I) ⊕ Y)) :=
  ⟨protectedCode H C⟩

end UnitaryQFT.Voting
