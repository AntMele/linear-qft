import HexagonV2.Physical.Uncompute

/-!
# Disjoint selections with zero padding
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem Pick.of_bits (s : Pos B → Option (Pos A))
    (hi : ∀ i j k, s i = some k → s j = some k → i = j)
    (he : ∀ (x : A) (i : Pos B), atBit (f x) i = ((s i).map (atBit x)).getD false) :
    Pick f := by
  let e := fun i => match s i with
    | none => (Sum.inr i : Pos A ⊕ Pos B)
    | some k => Sum.inl k
  have inj : Function.Injective e := by
    intro i j h
    dsimp [e] at h
    split at h <;> split at h
    · exact Sum.inr.inj h
    · contradiction
    · contradiction
    · cases Sum.inl.inj h
      exact hi _ _ _ (by assumption) (by assumption)
  refine ⟨⟨e,inj⟩,fun x i => ?_⟩
  change _ = atBit (x,zeros B) (e i)
  rw [he]
  cases hs : s i <;> simp [e,hs]

theorem Pick.cells (A : Type) [Reg A] (s : J → Option I)
    (hi : ∀ i j k, s i = some k → s j = some k → i = j) :
    Pick (fun x : I → A => fun j => ((s j).map x).getD (zeros A)) := by
  apply Pick.of_bits (A:=I → A) (B:=J → A) (fun j : J × Pos A => (s j.1).map (fun i => (i,j.2)))
  · rintro ⟨i,u⟩ ⟨j,v⟩ ⟨k,w⟩
    cases h : s i <;> cases g : s j <;> simp
    intro e t
    cases e
    cases t
    exact Prod.ext (hi _ _ _ h g) rfl
  · rintro x ⟨j,w⟩
    cases hs : s j <;> simp [hs]

theorem Pick.fst (A B : Type) [Reg A] [Reg B] :
    Pick (fun z : A × B => z.1) :=
  ⟨⟨fun i => Sum.inl (Sum.inl i),fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩,fun _ _ => rfl⟩

theorem Pick.snd (A B : Type) [Reg A] [Reg B] :
    Pick (fun z : A × B => z.2) :=
  ⟨⟨fun i => Sum.inl (Sum.inr i),fun _ _ h => Sum.inr.inj (Sum.inl.inj h)⟩,fun _ _ => rfl⟩

omit [Fintype A] [Fintype B] in
theorem Computes.onFirst (hf : Computes f g d) (C : Type) [Reg C] [DecidableEq C] :
    Computes (fun x : A × C => f x.1) g d := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  have hw := Wiring.swapLast A C (B × R)
  refine .mk ((hf.left C).view hw) wf ?_
  rintro ⟨x,c⟩
  obtain ⟨z,hz⟩ := ef x
  exact ⟨z,congrArg (fun v : A × B × R => ((v.1,c),v.2)) hz⟩

omit [Fintype A] [Fintype B] in
theorem Computes.onSecond (hf : Computes f g d) (C : Type) [Reg C] [DecidableEq C] :
    Computes (fun x : C × A => f x.2) g d := (hf.onFirst C).input (Wiring.comm C A)

end HexagonV2.Physical
