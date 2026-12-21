import UnitaryQFT.Wired.Add

/-! Each destination bit either reads an input wire or has a fixed value. The list prints at most six elementary gates per bit, with no scratch space. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] {b n : ℕ}

abbrev Read (A B : Type) [Reg A] [Reg B] := Pos B → Bool ⊕ Pos A

def Reads (r : Read A B) (f : A → B) : Prop :=
  ∀ x j, atBit (f x) j = Sum.elim id (atBit x) (r j)

def readsId (A : Type) [Reg A] : Read A A := Sum.inr

theorem reads_id (A : Type) [Reg A] : Reads (readsId A) id := fun _ _ => rfl

def putBit (j : Pos B) (b : Bool ⊕ Pos A) : Circuit (A × B) :=
  match b with
  | .inl false => ⟨0,fun _ => []⟩
  | .inl true => flipAt (.inr j)
  | .inr i => toggle (.inl i) (.inr j) (by intro h; cases h)

theorem put_clean (j : Pos B) (v : Bool ⊕ Pos A) : (putBit (A:=A) (B:=B) j v).aux = 0 := by
  rcases v with ((_|_)|_) <;> rfl

theorem put_size (j : Pos B) (v : Bool ⊕ Pos A) : Size (putBit (A:=A) (B:=B) j v) 6 := by
  rcases v with ((_|_)|_)
  · exact (empty_size _).mono (by decide)
  · exact flipAt_size _
  · exact (toggle_size (by intro h; cases h)).mono (by decide)

def put (r : Read A B) (l : List (Pos B)) : Circuit (A × B) :=
  ⟨0,fun p => l.flatMap fun i =>
    (putBit (A:=A) (B:=B) i (r i)).emit (p.take (le_of_eq (put_clean (A:=A) (B:=B) i _)))⟩

theorem put_cons (r : Read A B) (i : Pos B) (l : List (Pos B)) :
    put r (i::l) = seq (putBit i (r i)) (put r l) := by
  have hs (c : Circuit (A × B)) (hc : c.aux = 0) :
      (⟨0,fun p => c.emit (p.take (le_of_eq hc)) ++ (put r l).emit p⟩ : Circuit (A × B)) =
        seq c (put r l) := by
    rcases c with ⟨a,F⟩
    change a = 0 at hc
    subst a
    refine congrArg (fun f : ∀ n, Place (A × B) n 0 → List (Gate n) =>
      Circuit.mk (A:=A × B) 0 (fun {n} => f n)) ?_
    funext n p
    have e₁ : p.take (le_refl 0) = fst (a:=0) (b:=0) p := samePlace fun _ => rfl
    have e₂ : p = snd (a:=0) (b:=0) p := samePlace fun _ => rfl
    exact congrArg₂ (· ++ ·) (congrArg F e₁) (congrArg (put r l).emit e₂)
  exact hs _ (put_clean (A:=A) (B:=B) i (r i))

theorem put_length (r : Read A B) (l : List (Pos B)) : Size (put r l) (6*l.length) := by
  induction l with
  | nil => exact empty_size _
  | cons j l ih =>
    rw [put_cons,List.length_cons]
    exact ((put_size _ _).seq ih).mono (by omega)

def order (e : Pos B ≃ Fin b) : List (Pos B) := (List.finRange b).map e.symm

def copy (e : Pos B ≃ Fin b) (r : Read A B) : Circuit (A × B) := put r (order (B:=B) e)

theorem copy_size (e : Pos B ≃ Fin b) (r : Read A B) : Size (copy e r) (6*b) := by
  simpa [copy,order] using put_length r (order (B:=B) e)

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {r : Read A B} {f : A → B}

omit [Fintype A] [Fintype B] in
theorem Reads.bit (h : Reads r f) (j : Pos B) :
    Has (putBit (A:=A) (B:=B) j (r j)) (move (fun z => (z.1,xorSubset {j} z.2 (f z.1)))) := by
  have he (z : A × B) (l : Pos (A × B)) (hl : l ≠ Sum.inr j) :
      atBit (z.1,xorSubset {j} z.2 (f z.1)) l = atBit z l := by
    rcases l with i|i
    · rfl
    · simp [show i ≠ j from fun hi => hl (congrArg Sum.inr hi)]
  cases hv : r j with
  | inl v =>
    cases v
    · apply (empty_move _).changeMove
      intro z
      refine Prod.ext rfl (bit_ext fun i => ?_)
      by_cases hi : i = j
      · subst i
        simp [h _ _,hv]
      · simp [hi]
    · refine flipAt_has _ ?_ he
      intro z
      simp [h _ _,hv]
  | inr i =>
    refine toggle_has (by intro h; cases h) ?_ he
    intro z
    simp [h _ _,hv]

theorem Reads.put (h : Reads r f) (l : List (Pos B)) (hl : l.Nodup) :
    Has (Wired.put r l) (move (fun z => (z.1,xorSubset l.toFinset z.2 (f z.1)))) := by
  induction l with
  | nil =>
    apply (empty_move _).changeMove
    intro z
    exact Prod.ext rfl (bit_ext fun i => by simp)
  | cons j l ih =>
    rw [put_cons]
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
    apply ((h.bit j).thenMove (ih ht)).changeMove
    intro z
    refine Prod.ext rfl (bit_ext fun i => ?_)
    by_cases hi : i = j
    · subst i
      simp [hn]
    · simp [hi]

theorem Reads.copy (h : Reads r f) (e : Pos B ≃ Fin b) :
    Has (Wired.copy e r) (move (fun z => (z.1,xorSubset univ z.2 (f z.1)))) := by
  have hu : (order (B:=B) e).toFinset = univ := by
    ext i
    simp [order]
    exact e.symm.surjective i
  have hc := h.put (order (B:=B) e) ((List.nodup_finRange b).map e.symm.injective)
  rw [hu] at hc
  exact hc

end UnitaryQFT.Preprocessing.Wired
