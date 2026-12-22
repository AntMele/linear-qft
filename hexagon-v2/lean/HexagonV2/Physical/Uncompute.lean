import HexagonV2.Physical.Compose

/-!
# Copy the answer once and reverse the computation
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

private def prepareStep (A B C R : Type) : ((A × B) × C × R) ≃ ((A × C × R) × B) where
  toFun z := ((z.1.1,(z.2.1,z.2.2)),z.1.2)
  invFun z := ((z.1.1,z.2),(z.1.2.1,z.1.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prepareStep_layout (A B C R : Type) [Reg A] [Reg B] [Reg C] [Reg R] :
    Wiring (prepareStep A B C R) := by
  rintro ((k|(k|k))|k)
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩

private def copyStep (A B C R : Type) : ((A × B) × C × R) ≃ ((C × B) × A × R) where
  toFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  invFun z := ((z.2.1,z.1.2),(z.1.1,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem copyStep_layout (A B C R : Type) [Reg A] [Reg B] [Reg C] [Reg R] :
    Wiring (copyStep A B C R) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩


variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Computes

theorem rows (hf : Computes f g d) (I : Type) [Fintype I] [DecidableEq I] :
    Computes (fun x : I → A => fun i => f (x i)) (Fintype.card I*g) d := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  have hw := (split_layout I A (B × R)).trans ((Wiring.refl _).prod (split_layout I B R))
  refine .mk ((Moves.rows (I:=I) (F:=fun _ => F) (fun _ => hf)).view hw.symm) ?_ ?_
  · simpa only [width_array,Nat.mul_add] using Nat.mul_le_mul_left (Fintype.card I) wf
  intro x
  choose z hz using fun i => ef (x i)
  exact ⟨z,by simp [splitRows,hz]⟩

theorem clean (h : Computes f g d) :
    Moves (toggle f) (18*g) (8*d+9) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := h
  obtain ⟨G,hg,hgf⟩ := hf.inverse
  have hw := prepareStep_layout A B B R
  have p := (hf.left B).view hw
  have q := ((duplicate B).left (A × R)).view (copyStep_layout A B B R)
  have r := (hg.left B).view hw
  refine (((p.seq q).seq r).clean (f:=toggle f) ?_).mono (by simp only [width_prod]; omega)
    (by omega)
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := ef x
  have he := hgf (x,zeros B,zeros R)
  rw [hz] at he
  simp [prepareStep,copyStep,hz,he,toggle]

end Computes

theorem exchange (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Moves (fun z : A × A => (z.2,z.1)) (27*width A) 27 := by
  have p := duplicate A
  have q := p.view (Wiring.comm A A)
  apply (((p.seq q).seq p).mono (by omega) le_rfl).change
  rintro ⟨x,y⟩
  apply Prod.ext <;> apply bit_ext <;> intro k <;>
    simp [toggle]
  all_goals cases atBit x k <;> cases atBit y k <;> rfl

theorem Computes.asMove {f r : A → A} (hf : Computes f g d) (hr : Computes r h t)
    (he : ∀ x, r (f x) = x) :
    Moves f (18*(g+h)+28*width A) (8*(d+t)+45) := by
  have p := hf.clean
  have q := hr.clean.view (Wiring.comm A A)
  refine (((p.seq q).seq (exchange A)).clean (f:=f) ?_).mono (by omega) (by omega)
  intro x
  simp [toggle,xorSubset_zero,he,xorSubset_again]

end HexagonV2.Physical
