import HexagonV2.Banks.Position

/-!
# Laying out the input bank

The first stripe exposes the group's own input bits and the second
stripe exposes those of its predecessor. The third stripe holds the
offsets. An additional copy of the input supplies the global table.
-/

noncomputable section
namespace HexagonV2.Banks
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Arrange HexagonV2.Atoms HexagonV2.Ports
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D u a b c : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Prev (m : ℕ) := {i : Fin m // 0 < i.val}

abbrev LowEdge (q g m D : ℕ) :=
  Fin m × Fin (2^D) ⊕ Prev m × Fin (2^D) ⊕ Pair q g ⊕ Fin (q*(g+1))

abbrev Triple (q g : ℕ) := In q g × In q g × In q g

def prior (i : Prev m) : Fin m :=
  ⟨i.val.val-1,by omega⟩

theorem prior_inj : Function.Injective (prior (m:=m)) := by
  intro i j h
  have he : i.val.val - 1 = j.val.val - 1 := congrArg Fin.val h
  exact Subtype.ext (Fin.ext (by omega))

def wideAddr (h : q*(g+1) = m*2^D) (i : Fin m) (j : Fin (2^D)) : Fin (q*(g+1)) :=
  ⟨2^D*i.val+j.val, by rw [h, mul_comm m]; exact index_lt i.isLt j.isLt⟩

@[simp] theorem wideAddr_eq {h : q*(g+1) = m*2^D} {i k : Fin m} {j l : Fin (2^D)} :
    wideAddr h i j = wideAddr h k l ↔ i=k ∧ j=l := by
  simp only [Fin.ext_iff, wideAddr, index_eq j.isLt l.isLt]

def lowSrc (h : q*(g+1) = m*2^D) : LowEdge q g m D →
    InPos q g ⊕ InPos q g ⊕ InPos q g
  | .inl (i,j) => Sum.inl (Sum.inl (wideAddr h i j))
  | .inr (.inl (i,j)) => Sum.inr (Sum.inl (Sum.inl (wideAddr h (prior i) j)))
  | .inr (.inr (.inl s)) => Sum.inl (Sum.inr s)
  | .inr (.inr (.inr b)) => Sum.inr (Sum.inr (Sum.inl b))

def lowDst (h : q*(g+1) = m*2^D) (hu : q*(g+1) ≤ 2^u) :
    LowEdge q g m D → TablePos m D u
  | .inl (i,j) => Sum.inl (i,seg 0 j)
  | .inr (.inl (i,j)) => Sum.inl (i.val,seg 1 j)
  | .inr (.inr (.inl s)) => Sum.inl (packet h s,seg 2 (offset D s))
  | .inr (.inr (.inr b)) => Sum.inr ⟨b.val,b.isLt.trans_le hu⟩

theorem lowSrc_inj (h : q*(g+1) = m*2^D) : Function.Injective (lowSrc h) := by
  rintro (⟨i,j⟩|⟨i,j⟩|s|b) (⟨k,l⟩|⟨k,l⟩|t|c) e <;>
    simp [lowSrc,prior_inj.eq_iff] at e ⊢
  all_goals exact e

theorem lowDst_inj (h : q*(g+1) = m*2^D) (hu : q*(g+1) ≤ 2^u) :
    Function.Injective (lowDst h hu) := by
  rintro (⟨i,j⟩|⟨i,j⟩|s|b) (⟨k,l⟩|⟨k,l⟩|t|c) e <;>
    simp [lowDst,packet_inj] at e ⊢
  all_goals first | exact e | exact ⟨Subtype.ext e.1,e.2⟩ | exact Fin.ext e

theorem low_table (h : q*(g+1) = m*2^D) (hu : q*(g+1) ≤ 2^u) :
    ∃ f : In q g → Table m D u,
      Computes f (3*(width (In q g)*9)+10*width (Table m D u)) 36 ∧
      ∀ (x : In q g) (e : LowEdge q g m D),
        atBit (f x) (lowDst h hu e) = atBit (x,x,x) (lowSrc h e) := by
  obtain ⟨f,hf,he⟩ := matched (A:=Triple q g) (B:=Table m D u)
    _ _ (lowSrc_inj h) (lowDst_inj h hu)
  have hc := Computes.copy (In q g)
  exact ⟨_, ((hc.fork (hc.fork hc)).seq hf).mono (by omega) le_rfl,fun x => he (x,x,x)⟩

end HexagonV2.Banks
