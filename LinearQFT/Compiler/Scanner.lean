import LinearQFT.Compiler.Split

/-! Causal single-bit readouts can be performed one bit at a time. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

structure Scanner (P g : ℕ) (I : Type) where
  time : I → ℕ
  unitary : (I → Bool) → I → Sq Bool
  cost : ∀ t i, Gates P (unitary t i) g 0
  causal : ∀ t s i, (∀ j, time j < time i → t j = s j) → unitary t i = unitary s i

namespace Scanner
variable {P : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def scan (R : Scanner P g I) (A : Type) [DecidableEq A] : Process (A × (I → Bool)) A :=
  ⟨I → Bool, fun t => of fun a x =>
     if a = x.1 then ∏ i, R.unitary t i (t i) (x.2 i) else 0⟩

def tail (R : Scanner P g I) (i : I) (b : Bool) : Scanner P g (ExceptAt i) where
  time j := R.time j.val
  unitary t j := R.unitary (insertBit i b t) j.val
  cost _ _ := R.cost _ _
  causal t s j h := by
    apply R.causal
    intro l hl
    by_cases he : l = i
    · subst l
      rw [insert_self,insert_self]
    · have h₁ := insert_other i b t ⟨l,he⟩
      have h₂ := insert_other i b s ⟨l,he⟩
      exact h₁.trans ((h _ hl).trans h₂.symm)

def isolate (A : Type) (i : I) : A × (I → Bool) ≃ (A × (ExceptAt i → Bool)) × Bool :=
  ((Equiv.refl A).prodCongr ((Equiv.piSplitAt i (fun _ => Bool)).trans
    (Equiv.prodComm _ _))).trans (Equiv.prodAssoc _ _ _).symm

theorem isolate_wire (A : Type) [Reg A] (i : I) : Wiring (isolate A i) :=
  ((Wiring.refl A).prod ((cut_wire i Bool).trans (Wiring.comm _ _))).trans
    (Wiring.assoc _ _ _).symm

def ahead (R : Scanner P g I) (i : I) := R.unitary (fun _ => false) i

def stage (R : Scanner P g I) (A : Type) [Fintype A] [DecidableEq A] (i : I) :=
  (measureRight (A × (ExceptAt i → Bool)) (R.ahead i)).bind
    (fun b => (R.tail i b).scan A)

omit [Reg A] in
theorem factor (R : Scanner P g I) (i : I) (hi : ∀ j, R.time i ≤ R.time j)
    (t : I → Bool) :
    (R.scan A).K t = ((R.stage A i).K ⟨t i,rest i t⟩).submatrix (Equiv.refl A)
      (isolate A i) := by
  ext a ⟨c,x⟩
  have he : R.ahead i = R.unitary t i :=
    R.causal _ _ _ (fun j hj => False.elim ((hi j).not_gt hj))
  change (if a = c then ∏ l, R.unitary t l (t l) (x l) else 0) =
    (((R.tail i (t i)).scan A).K (rest i t) *
      (measureRight (A × (ExceptAt i → Bool)) (R.ahead i)).K (t i))
        a ((c,rest i x), x i)
  rw [Matrix.mul_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  simp only [measure_entry,he,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  simp only [scan,of_apply,tail,insert_same,rest,mul_comm,mul_ite,zero_mul]

theorem simulate (h : Rotations S P k) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    (R : Scanner P g I) :
    Sim S (R.scan A) (9*(g+1)*Fintype.card I) (k*g*Fintype.card I) := by
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    cases isEmpty_or_nonempty I with
    | inl he =>
      have hz : Fintype.card I = 0 := Fintype.card_eq_zero
      rw [← hn,hz,mul_zero,mul_zero]
      have hh := Sim.fixed (S := S) (Runtime.read A (I → Bool))
      rw [width_array,hz,zero_mul] at hh
      refine hh.rename (Equiv.refl _) ?_
      intro (t : I → Bool)
      ext a ⟨c,x⟩
      change (if a = c then ∏ l, R.unitary t l (t l) (x l) else 0) =
        if (a,t) = (c,x) then (1:ℂ) else 0
      simp [Subsingleton.elim t x]
    | inr ne =>
      obtain ⟨i,_,hi⟩ := exists_min_image univ R.time univ_nonempty
      have hi' : ∀ j, R.time i ≤ R.time j := fun j => hi j (mem_univ _)
      have hd := cut_card i
      have hl : Fintype.card (ExceptAt i) < Fintype.card I := by omega
      have htail (b : Bool) : Sim S ((R.tail i b).scan A) (9*(g+1)*Fintype.card (ExceptAt i))
          (k*g*Fintype.card (ExceptAt i)) :=
        ih (Fintype.card (ExceptAt i)) (by omega) (R.tail i b) rfl
      have hh : Sim S (R.stage A i) (9*(g+1)+9*(g+1)*Fintype.card (ExceptAt i))
          (k*g+k*g*Fintype.card (ExceptAt i)) :=
        Sim.bind (C := A) (F := measureRight (A × (ExceptAt i → Bool)) (R.ahead i))
          (G := fun b => (R.tail i b).scan A)
          (h.read_one _ (R.cost (fun _ => false) i)) (fun b => htail b)
      rw [← hn,hd,mul_add _ 1,mul_one,mul_add (k*g),mul_one]
      exact (hh.view (Wiring.refl A) (isolate_wire A i)).rename (H := R.scan A)
        ((Equiv.piSplitAt i (fun _ => Bool)).trans
          (Equiv.sigmaEquivProd Bool (ExceptAt i → Bool)).symm) (R.factor (A := A) i hi')

end Scanner

end LinearQFT.Compiler
