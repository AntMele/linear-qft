import HexagonV2.Lookup.Budget

/-!
# Passing untouched inputs between subcircuits

An address is copied to the two child selectors at a node. Their
data registers pass through unchanged until the selectors use them.
Charging for the address copies suffices.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

private def linkFirst (A B C D R S : Type) : ((A × D) × C × B × R × S) ≃ ((A × B × R) × D × C × S) where
  toFun z := ((z.1.1,(z.2.2.1,z.2.2.2.1)),(z.1.2,(z.2.1,z.2.2.2.2)))
  invFun z := ((z.1.1,z.2.1),(z.2.2.1,(z.1.2.1,(z.1.2.2,z.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem linkFirst_layout (A B C D R S : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg R] [Reg S] :
    Wiring (linkFirst A B C D R S) := by
  rintro ((k|(k|k))|(k|(k|k)))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

private def linkNext (A B C D R S : Type) : ((A × D) × C × B × R × S) ≃ ((A × R) × (B × D) × C × S) where
  toFun z := ((z.1.1,z.2.2.2.1),((z.2.2.1,z.1.2),(z.2.1,z.2.2.2.2)))
  invFun z := ((z.1.1,z.2.1.2),(z.2.2.1,(z.2.1.1,(z.1.2,z.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem linkNext_layout (A B C D R S : Type) [Reg A] [Reg B] [Reg C] [Reg D] [Reg R] [Reg S] :
    Wiring (linkNext A B C D R S) := by
  rintro ((k|k)|((k|k)|(k|k)))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

theorem feed {C : Type} [Reg C] [Fintype C] [DecidableEq C]
    {f : A → B} {v : B × D → C} (hf : Computes f g d) (hv : Computes v a b) :
    Computes (fun z : A × D => v (f z.1,z.2)) (g+a) (d+b) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  obtain @⟨S,_,_,_,G,hv,wv,ev⟩ := hv
  have p := (hf.left (D × C × S)).view (linkFirst_layout A B C D R S)
  have q := (hv.right (A × R)).view (linkNext_layout A B C D R S)
  refine .mk (p.seq q) (by simp only [width_prod]; omega) ?_
  rintro ⟨x,y⟩
  obtain ⟨z,hz⟩ := ef x
  obtain ⟨w,hw⟩ := ev (f x,y)
  exact ⟨(f x,z,w),by simp [linkFirst,linkNext,hz,hw]⟩

end HexagonV2.Lookup
