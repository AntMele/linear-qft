import UnitaryQFT.Product.LabelArray
import UnitaryQFT.Encoding.ControlParity

/-! A selected monomial has two independent tests. The bit product
must pass, and its coefficient may be zero. We retain both bits to
implement the convention that the unit part of zero is one. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Finset Taylor

abbrev Slot := Bool × Flags

def combine (x : Slot × Slot) : Slot :=
  let a := x.1.2
  let b := x.2.2
  (x.1.1 && x.2.1, !(!a.1 && !b.1),
    (a.2.1 ^^ b.2.1) ^^ (a.2.2 && b.2.2), a.2.2 ^^ b.2.2)

private theorem fourth_mul (a b c d : Bool) :
    Encoding.sign ((a ^^ c) ^^ (b && d)) * (if b ^^ d then Complex.I else 1) =
      (Encoding.sign a * (if b then Complex.I else 1)) *
        (Encoding.sign c * (if d then Complex.I else 1)) := by
  rw [Sparse.sign_xor,Sparse.sign_xor,mul_mul_mul_comm (Encoding.sign a)]
  cases b <;> cases d <;> simp [Encoding.sign,Complex.I_mul_I]

theorem combine_correct (a b : Slot) :
    flagValue (combine (a,b)).2 = flagValue a.2 * flagValue b.2 := by
  by_cases ha : a.2.1 = true
  · simp [combine,flagValue,ha]
  by_cases hb : b.2.1 = true
  · simp [combine,flagValue,hb]
  simpa [combine,flagValue,ha,hb,Encoding.sign] using
    fourth_mul a.2.2.1 a.2.2.2 b.2.2.1 b.2.2.2

theorem combine_cost : Computes combine 200 := by
  have hc : ∀ f : Slot × Slot → Bool, Projection f → Computes f 0 :=
    fun _ h => Computes.proj h
  have h₁ := (hc (fun z => z.1.1) (Projection.fst.comp Projection.fst)).conjunction
    (hc (fun z => z.2.1) (Projection.fst.comp Projection.snd))
  have a : Projection (fun z : Slot × Slot => z.1.2) := Projection.snd.comp Projection.fst
  have b : Projection (fun z : Slot × Slot => z.2.2) := Projection.snd.comp Projection.snd
  have h₂ := ((Computes.proj (Projection.fst.comp a)).negate.conjunction
    (Computes.proj (Projection.fst.comp b)).negate).negate
  have u := Computes.proj (Projection.fst.comp (Projection.snd.comp a))
  have v := Computes.proj (Projection.fst.comp (Projection.snd.comp b))
  have i := Computes.proj (Projection.snd.comp (Projection.snd.comp a))
  have j := Computes.proj (Projection.snd.comp (Projection.snd.comp b))
  have h₃ := Sparse.bit_xor (Sparse.bit_xor u v) (i.conjunction j)
  exact (h₁.pair (h₂.pair (h₃.pair (Sparse.bit_xor i j)))).mono (by decide)

def finish (x : Bool × Slot) : Flags :=
  (!(x.1 && x.2.1), !x.2.2.1 && x.2.2.2.1, !x.2.2.1 && x.2.2.2.2)

theorem finish_correct (u : Bool) (x : Slot) :
    flagValue (finish (u,x)) =
      if u && x.1 then unitPart (flagValue x.2) else 0 := by
  rcases x with ⟨v,a,b,c⟩
  by_cases h : (u && v) = true
  · cases a <;> cases b <;> cases c <;> simp [finish,flagValue,unitPart,h]
  · simp [finish,flagValue,h]

theorem finish_cost : Computes finish 180 := by
  have h := Computes.proj (show Projection (fun z : Bool × Slot => z.1) from Projection.fst)
  have g : Projection (fun z : Bool × Slot => z.2.2) := Projection.snd.comp Projection.snd
  have ha := (h.conjunction (Computes.proj (Projection.fst.comp Projection.snd))).negate
  have hb := (Computes.proj (Projection.fst.comp g)).negate
  have hc := hb.conjunction (Computes.proj (Projection.fst.comp (Projection.snd.comp g)))
  have hd := hb.conjunction (Computes.proj (Projection.snd.comp (Projection.snd.comp g)))
  exact (ha.pair (hc.pair hd)).mono (by decide)

variable {X I : Type} [Reg X] [Fintype I] [DecidableEq I] {g : ℕ}

theorem aggregate {f : X → I → Slot} (hf : ∀ i, Computes (fun x => f x i) g) :
    ∃ b : Bool × X → Flags, Computes b (Fintype.card I*(g+200)+180) ∧
      ∀ u x, flagValue (b (u,x)) =
        if u && decide (∀ i, (f x i).1 = true) then unitPart (∏ i, flagValue (f x i).2) else 0 := by
  have aux (S : Finset I) : ∃ a : X → Slot, Computes a (S.card*(g+200)) ∧
      ∀ x, ((a x).1 = true ↔ ∀ i ∈ S, (f x i).1 = true) ∧
        flagValue (a x).2 = ∏ i ∈ S, flagValue (f x i).2 := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨_,by simpa using Computes.proj (Projection.const (A:=X) (true,false,false,false)),
        by simp [flagValue]⟩
    | @insert i S hi ih =>
      obtain ⟨a,ha,he⟩ := ih
      rw [card_insert_of_notMem hi,Nat.succ_mul,show S.card*(g+200)+(g+200)=
        g+S.card*(g+200)+200 by omega]
      refine ⟨_,((hf i).pair ha).seq combine_cost,fun x => ⟨?_,?_⟩⟩
      · change ((f x i).1 && (a x).1) = true ↔ _
        simp [(he x).1]
      · rw [combine_correct,(he x).2,prod_insert hi]
  obtain ⟨a,ha,he⟩ := aux univ
  rw [card_univ] at ha
  have hfst := Computes.proj (show Projection (fun z : Bool × X => z.1) from Projection.fst)
  refine ⟨_,((hfst.pair (ha.pre Projection.snd)).seq finish_cost).mono (by omega),fun u x => ?_⟩
  rw [finish_correct,(he x).2]
  simp [(he x).1]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
