import UnitaryQFT.Product.LabelEvaluation
import UnitaryQFT.Encoding.ControlIndex

/-! A direct implementation of the addressed reads. This gives
a finite circuit without the multiselection bound of Appendix K.
The subsequent evaluation accepts any circuit implementing these
same reads. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Voting.Sort

variable {s p q : ℕ}

def addressBit (v : Word s × Word (logSize s)) := bit v.1 v.2.val

private def select (z : Word s × LinearQFT.Bits s) : Bool :=
  !decide (∀ i : Fin s, (!(z.2 i && bit z.1 i.val)) = true)

private theorem select_cost (s : ℕ) :
    Computes (select (s:=s)) (s*107+5) := by
  let f := fun z : Word s × LinearQFT.Bits s => fun i : Fin s => !(z.2 i && bit z.1 i.val)
  have hc (i : Fin s) : Computes (fun z => f z i) 56 := by
    have hu : Projection (fun z : Word s × LinearQFT.Bits s => z.2 i) :=
      (get_proj i).comp Projection.snd
    have hv : Projection (fun z : Word s × LinearQFT.Bits s => bit z.1 i.val) :=
      fun _ => .inr ⟨.inl i,fun _ => rfl⟩
    exact ((Computes.proj hu).conjunction (Computes.proj hv)).negate
  have hh := (Computes.every (f:=f) hc).negate
  rw [Fintype.card_fin] at hh
  convert hh using 1
  funext z
  simp [select,f]

theorem addressBit_cost (hs : 1 ≤ s) : Computes (addressBit (s:=s)) (616*s) := by
  have hc : 2^logSize s ≤ 4*s := by
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (paper_width_bounds hs).2.1).trans ?_
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left 4 (Nat.pow_log_le_self _ (by omega))
  have he : addressBit (s:=s) =
      fun z => select (z.1,Sparse.oneHot s z.2) := by
    funext z
    apply Bool.eq_iff_iff.mpr
    simp [addressBit,select,Sparse.oneHot]
    constructor
    · intro h
      have hl : z.2.val < s := by
        by_contra! h'
        simp [bit_high z.1 h'] at h
      exact ⟨⟨_,hl⟩,rfl,h⟩
    · rintro ⟨i,hi,h⟩
      rwa [hi]
  rw [he]
  have hu := Computes.proj
    (show Projection (fun z : Word s × Word (logSize s) => z.1) from Projection.fst)
  have hv := (Sparse.oneHot_cost (logSize s) s).pre
    (show Projection (fun z : Word s × Word (logSize s) => z.2) from Projection.snd)
  exact ((hu.pair hv).seq (select_cost s)).mono (by omega)

abbrev Addresses (s q : ℕ) := Positions s q → Word (logSize s)

def readAt (z : Word s × Addresses s q) : Positions s q → Bool :=
  fun i => addressBit (z.1,z.2 i)

theorem readAt_direct (q : ℕ) (hs : 1 ≤ s) :
    Computes (readAt (s:=s) (q:=q)) (degree s q*(616*s)) := by
  have hh (i : Positions s q) : Computes (fun z : Word s × Addresses s q => readAt z i)
      (616*s) := (addressBit_cost hs).pre
    (projPair Projection.fst ((get_proj i).comp Projection.snd))
  simpa only [Positions,Fintype.card_fin] using (Computes.assemble (f:=readAt (s:=s) (q:=q)) hh)

abbrev Bus (s q : ℕ) := Shift s × (Positions s q → Header s)

def fetch (z : Bus s q) (i : Positions s q) : Bool × Bool :=
  (bit z.1.1 (z.2 i).2.2.2.1.val, bit z.1.2 (z.2 i).2.2.2.2.val)

theorem fetch_cost {g : ℕ} (h : Computes (readAt (s:=s) (q:=q)) g) :
    Computes (fetch (s:=s) (q:=q)) (2*g) := by
  have hl : Projection (fun v : Bus s q => (v.1.1,fun i => (v.2 i).2.2.2.1)) := by
    apply projPair (Projection.fst.comp Projection.fst)
    rintro ⟨i,j⟩
    exact .inr ⟨.inr (i,.inr (.inr (.inr (.inl j)))),fun _ => rfl⟩
  have hr : Projection (fun v : Bus s q => (v.1.2,fun i => (v.2 i).2.2.2.2)) := by
    apply projPair (Projection.snd.comp Projection.fst)
    rintro ⟨i,j⟩
    exact .inr ⟨.inr (i,.inr (.inr (.inr (.inr j)))),fun _ => rfl⟩
  have ht : Projection (fun z : (Positions s q → Bool) × (Positions s q → Bool) =>
      fun i => (z.1 i,z.2 i)) := by
    rintro ⟨i,j|j⟩
    · exact .inr ⟨.inl (i,j),fun _ => rfl⟩
    · exact .inr ⟨.inr (i,j),fun _ => rfl⟩
  rw [two_mul]
  exact ((h.pre hl).pair (h.pre hr)).map ht

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
