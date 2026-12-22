import HexagonV2.Transport.Contract

/-!
# Chaining record movements

The first computation retains a header for the final parallel check.
Wire its payload directly to the second computation. The retained
header and the unused second collection of port controls do not
require any extra gates.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def openFirst (X B C Y Z M N R S : Type) : ((X × B × C) × (Z × M × N) × Y × R × S) ≃ (((X × B) × (Y × M) × R) × C × Z × N × S) where
  toFun z := (((z.1.1,z.1.2.1),((z.2.2.1,z.2.1.2.1),z.2.2.2.1)),(z.1.2.2,(z.2.1.1,(z.2.1.2.2,z.2.2.2.2))))
  invFun z := ((z.1.1.1,(z.1.1.2,z.2.1)),((z.2.2.1,(z.1.2.1.2,z.2.2.2.1)),(z.1.2.1.1,(z.1.2.2,z.2.2.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem openFirst_layout (X B C Y Z M N R S : Type) [Reg X] [Reg B] [Reg C] [Reg Y] [Reg Z] [Reg M] [Reg N] [Reg R] [Reg S] :
    Wiring (openFirst X B C Y Z M N R S) := by
  rintro (((k|k)|((k|k)|k))|(k|(k|(k|k))))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩

private def openSecond (X B C Y Z M N R S : Type) : ((X × B × C) × (Z × M × N) × Y × R × S) ≃ (((Y × C) × (Z × N) × S) × X × B × M × R) where
  toFun z := (((z.2.2.1,z.1.2.2),((z.2.1.1,z.2.1.2.2),z.2.2.2.2)),(z.1.1,(z.1.2.1,(z.2.1.2.1,z.2.2.2.1))))
  invFun z := ((z.2.1,(z.2.2.1,z.1.1.2)),((z.1.2.1.1,(z.2.2.2.1,z.1.2.1.2)),(z.1.1.1,(z.2.2.2.2,z.1.2.2))))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem openSecond_layout (X B C Y Z M N R S : Type) [Reg X] [Reg B] [Reg C] [Reg Y] [Reg Z] [Reg M] [Reg N] [Reg R] [Reg S] :
    Wiring (openSecond X B C Y Z M N R S) := by
  rintro (((k|k)|((k|k)|k))|(k|(k|(k|k))))
  · exact ⟨Sum.inr (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inr k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inr k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr k))),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr (Sum.inl k)),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl (Sum.inr (Sum.inl k))),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl k))),fun _ => rfl⟩


variable {X Y Z C M N Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg C] [Reg M] [Reg N] [Reg Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype C] [Fintype M] [Fintype N] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq C] [DecidableEq M] [DecidableEq N]
  [DecidableEq Q] {g₁ g₂ d₁ d₂ f₁ f₂ h₁ h₂ : ℕ}

def chain (f : X × B → Y × M) (h : Y × C → Z × N) (x : X × B × C) :
    Z × M × N :=
  let v := f (x.1,x.2.1)
  let w := h (v.1,x.2.2)
  (w.1,v.2,w.2)

theorem chain_cost {f : X × B → Y × M} {h : Y × C → Z × N}
    (hf : Computes f g₁ d₁) (hh : Computes h g₂ d₂) :
    Computes (chain f h) (g₁+g₂) (d₁+d₂) := by
  obtain @⟨R,_,_,_,F,hf,wf,ef⟩ := hf
  obtain @⟨S,_,_,_,G,hh,wh,eh⟩ := hh
  have p := (hf.left (C × Z × N × S)).view (openFirst_layout X B C Y Z M N R S)
  have q := (hh.left (X × B × M × R)).view (openSecond_layout X B C Y Z M N R S)
  refine .mk (p.seq q) (by simp only [width_prod] at *; omega) ?_
  rintro ⟨x,b,c⟩
  obtain ⟨u,hu⟩ := ef (x,b)
  obtain ⟨v,hv⟩ := eh ((f (x,b)).1,c)
  simp only [zeros_prod] at hu hv
  exact ⟨((f (x,b)).1,u,v),by simp [openFirst,openSecond,hu,hv,chain]⟩

end HexagonV2.Transport
