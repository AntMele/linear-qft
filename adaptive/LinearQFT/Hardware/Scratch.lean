import LinearQFT.Assembly.Safety
import LinearQFT.Compiler.Runtime

/-! A frame for temporary qubits can be chosen from any finite supply of the requisite size. -/

noncomputable section
namespace LinearQFT.Hardware
open Circuit Assembly Compiler Matrix

variable {A B : Type} [Reg A] [Reg B] {S : Set Wire} {x : Frame A}

def order (A : Type) [Reg A] : List (Pos A) := Finset.univ.toList

theorem lists (A : Type) [Reg A] : Lists (order A) :=
  ⟨Finset.nodup_toList _,fun _ => by simp [order]⟩

theorem allocate (A : Type) [Reg A] (hs : S.Finite) (h : width A ≤ S.ncard) :
    ∃ x : Frame A, Owned S x := by
  letI := hs.fintype
  have hc : Fintype.card (Pos A) ≤ Fintype.card S := by
    rw [← Nat.card_eq_fintype_card (α := ↥S), Nat.card_coe_set_eq]
    exact h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨fun i => (f i).val,fun _ _ he => f.injective (Subtype.ext he),?_⟩
  rintro _ ⟨i,rfl⟩
  exact (f i).property

theorem enough (hs : S.Finite) (hx : Owned S x) :
    (S \ Set.range x).ncard + width A = S.ncard := by
  rw [← Set.ncard_diff_add_ncard_of_subset hx.2 hs,Set.ncard_range_of_injective hx.1,
    Nat.card_eq_fintype_card]
  rfl

theorem free (hx : Owned S x) : Good (S \ Set.range x) x :=
  ⟨hx.1,fun i h => h.2 ⟨i,rfl⟩⟩

theorem translate {e : A ≃ B} (h : Wiring e) (x : Frame A) :
    ∃ y : Frame B, View e x y := by
  choose r hr using h
  exact ⟨fun i => x (r i),fun i => ⟨r i,rfl,hr i⟩⟩

theorem parts (u : Frame (A × B)) : ∃ (x : Frame A) (y : Frame B), u = pair x y :=
  ⟨fun i => u (.inl i),fun j => u (.inr j),by funext i; cases i <;> rfl⟩

end LinearQFT.Hardware
