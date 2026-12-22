import HexagonV2.Physical.Compute

/-!
# Serial composition, shared inputs and independent inputs
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

private def firstStep (A B C R S : Type) : (A × C × B × R × S) ≃ ((A × B × R) × C × S) where
  toFun z := ((z.1,(z.2.2.1,z.2.2.2.1)),(z.2.1,z.2.2.2.2))
  invFun z := (z.1.1,(z.2.1,(z.1.2.1,(z.1.2.2,z.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem firstStep_layout (A B C R S : Type) [Reg A] [Reg B] [Reg C] [Reg R] [Reg S] :
    Wiring (firstStep A B C R S) := by
  rintro ((k|(k|k))|(k|k))
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

private def secondStep (A B C R S : Type) : (A × C × B × R × S) ≃ ((A × R) × B × C × S) where
  toFun z := ((z.1,z.2.2.2.1),(z.2.2.1,(z.2.1,z.2.2.2.2)))
  invFun z := (z.1.1,(z.2.2.1,(z.2.1,(z.1.2,z.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem secondStep_layout (A B C R S : Type) [Reg A] [Reg B] [Reg C] [Reg R] [Reg S] :
    Wiring (secondStep A B C R S) := by
  rintro ((k|k)|(k|(k|k)))
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

private def firstRead (A B C R S : Type) : (A × (B × C) × R × S) ≃ ((A × B × R) × C × S) where
  toFun z := ((z.1,(z.2.1.1,z.2.2.1)),(z.2.1.2,z.2.2.2))
  invFun z := (z.1.1,((z.1.2.1,z.2.1),(z.1.2.2,z.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem firstRead_layout (A B C R S : Type) [Reg A] [Reg B] [Reg C] [Reg R] [Reg S] :
    Wiring (firstRead A B C R S) := by
  rintro ((k|(k|k))|(k|k))
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr k)),fun _ => rfl⟩

private def secondRead (A B C R S : Type) : (A × (B × C) × R × S) ≃ ((A × C × S) × B × R) where
  toFun z := ((z.1,(z.2.1.2,z.2.2.2)),(z.2.1.1,z.2.2.1))
  invFun z := (z.1.1,((z.2.1,z.1.2.1),(z.2.2,z.1.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem secondRead_layout (A B C R S : Type) [Reg A] [Reg B] [Reg C] [Reg R] [Reg S] :
    Wiring (secondRead A B C R S) := by
  rintro ((k|(k|k))|(k|k))
  · exact ⟨Sum.inl k,fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩

private def twoRows (A B C D R S : Type) : ((A × C) × (B × D) × R × S) ≃ ((A × B × R) × C × D × S) where
  toFun z := ((z.1.1,(z.2.1.1,z.2.2.1)),(z.1.2,(z.2.1.2,z.2.2.2)))
  invFun z := ((z.1.1,z.2.1),((z.1.2.1,z.2.2.1),(z.1.2.2,z.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem twoRows_layout (A B C D R S : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg R] [Reg S] :
    Wiring (twoRows A B C D R S) := by
  rintro ((k|(k|k))|(k|(k|k)))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr k)),fun _ => rfl⟩

variable {C D : Type} [Reg C] [Reg D] [Fintype C] [Fintype D]
  [DecidableEq C] [DecidableEq D] {f : A → B} {r : B → C} {k : A → C}

namespace Computes

theorem seq (hf : Computes f g d) (hr : Computes r h t) :
    Computes (fun x => r (f x)) (g+h) (d+t) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  obtain @⟨S,_,_,_,G,hr,wr,er⟩ := hr
  have p := (hf.left (C × S)).view (firstStep_layout A B C R S)
  have q := (hr.right (A × R)).view (secondStep_layout A B C R S)
  refine .mk (p.seq q) (by simp only [width_prod]; omega) ?_
  intro x
  obtain ⟨z,hz⟩ := ef x
  obtain ⟨w,hw⟩ := er (f x)
  exact ⟨(f x,z,w),by simp [firstStep,secondStep,hz,hw]⟩

theorem fork (hf : Computes f g d) (hr : Computes k h t) :
    Computes (fun x => (f x,k x)) (g+h) (d+t) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  obtain @⟨S,_,_,_,G,hr,wr,er⟩ := hr
  have p := (hf.left (C × S)).view (firstRead_layout A B C R S)
  have q := (hr.left (B × R)).view (secondRead_layout A B C R S)
  refine .mk (p.seq q) (by simp only [width_prod]; omega) ?_
  intro x
  obtain ⟨z,hz⟩ := ef x
  obtain ⟨w,hw⟩ := er x
  exact ⟨(z,w),by simp [firstRead,secondRead,hz,hw]⟩

theorem tensor {k : C → D} (hf : Computes f g d) (hr : Computes k h t) :
    Computes (fun x : A × C => (f x.1,k x.2)) (g+h) (max d t) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  obtain @⟨S,_,_,_,G,hr,wr,er⟩ := hr
  have p := (hf.mono le_rfl (le_max_left d t)).tensor (hr.mono le_rfl (le_max_right d t))
  refine .mk (p.view (twoRows_layout A B C D R S)) (by simp only [width_prod]; omega) ?_
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := ef x
  obtain ⟨w,hw⟩ := er y
  exact ⟨(z,w),by simp [twoRows,hz,hw]⟩

end Computes
end HexagonV2.Physical
