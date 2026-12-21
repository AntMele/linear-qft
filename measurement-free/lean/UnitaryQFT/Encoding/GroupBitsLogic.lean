import UnitaryQFT.Encoding.Mask

/-!
Projecting an input bit is free. We charge a Boolean operation for
computing its result on a fresh qubit, using it as a control and
uncomputing it. Products of output registers use disjoint targets.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Computes
open LinearQFT LinearQFT.Circuit Finset

variable {X Y I : Type} [Reg X] [Reg Y] {g h : ℕ}

theorem toggle {f : X → Bool} (g : ℕ)
    (ht : ∀ (M : Type) [Reg M] [Fintype M] [DecidableEq M] (p : M → X), Projection p →
      Reversible 3 (fun z : M × Bool => (z.1,z.2 ^^ f (p z.1))) g g) :
    Computes f (2*g+1) := by
  intro M _ _ _ p hp T _ _ _ F k hk
  have hc := ht M p hp
  have hm := hk (M × Bool) Prod.fst Prod.snd Projection.fst Projection.snd
  have hu := ((((hc.left T).seq hm).seq (hc.left T)).view (Wiring.swapLast _ _ _))
  refine (Reversible.clean (f := useOn (fun x => F x (f (p x)))) hu ?_).mono ?_ ?_
  · rintro ⟨x,t⟩
    change ((x,F x (zeros Bool ^^ f (p x)) t),(zeros Bool ^^ f (p x)) ^^ f (p x)) = _
    simp [useOn]
  · rw [width_bool]; omega
  · rw [width_bool]; omega

theorem conjunction {f u : X → Bool} (hf : Computes f g) (hu : Computes u h) :
    Computes (fun x => f x && u x) (g+h+51) := by
  apply (hf.pair hu).seq (g := fun z : Bool × Bool => z.1 && z.2)
  apply toggle 25
  intro M _ _ _ p hp
  exact (projected_and (Projection.fst.comp hp) (Projection.snd.comp hp)).mono le_rfl (by decide)

theorem negate {f : X → Bool} (hf : Computes f g) :
    Computes (fun x => !(f x)) (g+5) := by
  apply hf.seq (g := Bool.not)
  apply toggle 2
  intro M _ _ _ p hp
  have ht := (bit_control (P:=3) (f:=p) (hp ())).seq (Reversible.x.right M)
  apply (ht.mono le_rfl (by decide : max 0 0 ≤ 2)).change
  rintro ⟨x,b⟩
  cases b <;> cases p x <;> simp

variable [Fintype I] [DecidableEq I]

/-- Test the conjunction of a finite family. The empty test accepts. -/
theorem every {f : X → I → Bool} (hf : ∀ i, Computes (fun x => f x i) g) :
    Computes (fun x => decide (∀ i, f x i = true)) (Fintype.card I*(g+51)) := by
  have aux (S : Finset I) :
      Computes (fun x => decide (∀ i ∈ S, f x i = true)) (S.card*(g+51)) := by
    induction S using Finset.induction_on with
    | empty => simpa using (proj (Projection.const (A := X) true))
    | @insert i S hi ih =>
      have he : (fun x => decide (∀ j ∈ insert i S, f x j = true)) =
          fun x => decide (∀ j ∈ S, f x j = true) && f x i := by
        funext x
        simp [Bool.and_comm]
      rw [he,card_insert_of_notMem hi,Nat.succ_mul,← add_assoc]
      exact ih.conjunction (hf i)
  simpa using aux univ

/-- Assemble a family of independently computed outputs by wiring. -/
theorem assemble {f : X → I → Y} (hf : ∀ i, Computes (fun x => f x i) g) :
    Computes f (Fintype.card I*g) := by
  have aux (S : Finset I) :
      Computes (fun x i => if i ∈ S then f x i else zeros Y) (S.card*g) := by
    induction S using Finset.induction_on with
    | empty => simpa using (proj (Projection.const (A := X) (fun _ : I => zeros Y)))
    | @insert i S hi ih =>
      let patch := fun (z : (I → Y) × Y) (j : I) => if j = i then z.2 else z.1 j
      have hw : Projection patch := by
        rintro ⟨j,l⟩
        by_cases hj : j = i
        · exact .inr ⟨Sum.inr l,fun x => by simp [patch,hj]⟩
        · exact .inr ⟨Sum.inl (j,l),fun x => by simp [patch,hj]⟩
      rw [card_insert_of_notMem hi,Nat.succ_mul]
      convert (ih.pair (hf i)).map hw using 1
      funext x j
      by_cases hj : j = i <;> simp [patch,hj]
  simpa using aux univ

end UnitaryQFT.Encoding.Computes
