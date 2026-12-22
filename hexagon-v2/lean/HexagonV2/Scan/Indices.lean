import HexagonV2.Physical.Tables
import HexagonV2.Physical.Selection
import HexagonV2.Arithmetic.Vector

/-!
# Selecting and padding rows

Every output position comes from a distinct input bit or a new zero.
Splitting consecutive pairs into two columns is a wire permutation.
-/

noncomputable section
namespace HexagonV2.Scan
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


omit [Fintype A] [DecidableEq A] in
theorem take_pick (A : Type) [Reg A] {f : I → J} (hf : Function.Injective f) :
    Pick (fun x : J → A => fun i => x (f i)) := by
  let e : Pos (I → A) ↪ Pos ((J → A) × (I → A)) :=
    ⟨fun z => Sum.inl (f z.1,z.2),by
      rintro ⟨i,u⟩ ⟨j,v⟩ h
      exact Prod.ext (hf (Prod.mk.inj (Sum.inl.inj h)).1) (Prod.mk.inj (Sum.inl.inj h)).2⟩
  exact ⟨e,fun _ _ => rfl⟩

theorem take_cost (A : Type) [Reg A] [Fintype A] [DecidableEq A] {f : I → J}
    (hf : Function.Injective f) :
    Computes (fun x : J → A => fun i => x (f i)) (10*(Fintype.card I*width A)) 9 := by
  rw [← width_array]
  exact (take_pick A hf).compute

def padded (x : Fin n → A) (i : Fin m) :=
  if h : i.val < n then x ⟨i.val,h⟩ else zeros A

omit [Fintype A] [DecidableEq A] in
theorem pad_pick (A : Type) [Reg A] (n m : ℕ) :
    Pick (padded (n:=n) (m:=m) (A:=A)) := by
  let e : Pos (Fin m → A) → Pos ((Fin n → A) × (Fin m → A)) :=
    fun z => if h : z.1.val < n then Sum.inl (⟨z.1.val,h⟩,z.2) else Sum.inr z
  have he : Function.Injective e := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    dsimp [e] at h
    split_ifs at h with h₁ h₂ h₂
    · exact Prod.ext (Fin.ext (congrArg (@Fin.val n) (Prod.mk.inj (Sum.inl.inj h)).1))
        (Prod.mk.inj (Sum.inl.inj h)).2
    · exact Sum.inr.inj h
  refine ⟨⟨e,he⟩,?_⟩
  rintro x ⟨i,u⟩
  change atBit (padded x i) u = atBit (x,zeros (Fin m → A)) (e (i,u))
  by_cases h : i.val < n
  · simp only [padded,e,dif_pos h]; rfl
  · simp only [padded,e,dif_neg h,zeros_array]; rfl

theorem pad_cost (A : Type) [Reg A] [Fintype A] [DecidableEq A] (n m : ℕ) :
    Computes (padded (n:=n) (m:=m) (A:=A)) (10*(m*width A)) 9 := by
  simpa only [width_array,Fintype.card_fin] using (pad_pick A n m).compute

def even (i : Fin n) : Fin (n*2) := ⟨2*i.val,by omega⟩
def odd (i : Fin n) : Fin (n*2) := ⟨2*i.val+1,by omega⟩

theorem cases_pair {P : Fin (n*2) → Prop} (he : ∀ i, P (even i)) (ho : ∀ i, P (odd i))
    (i : Fin (n*2)) : P i := by
  let j : Fin n := ⟨i.val/2,by omega⟩
  have hh : i = even j ∨ i = odd j := by simp only [Fin.ext_iff,even,odd,j]; omega
  rcases hh with h|h
  · exact h.symm ▸ he j
  · exact h.symm ▸ ho j

def pairs (n : ℕ) (A : Type) [Fintype A] :
    (Fin (n*2) → A) ≃ (Fin n → A × A) :=
  Equiv.ofBijective (fun x i => (x (even i), x (odd i)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y he
      exact funext (cases_pair (P:=fun i => x i = y i)
        (fun i => congrArg Prod.fst (congrFun he i))
        (fun i => congrArg Prod.snd (congrFun he i))),by
      simp [← sq,← pow_mul,mul_comm n]⟩)

theorem pairs_layout (n : ℕ) (A : Type) [Fintype A] [Reg A] :
    Wiring (pairs n A) := by
  rintro ⟨i,(u|u)⟩
  · exact ⟨(even i,u),fun _ => rfl⟩
  · exact ⟨(odd i,u),fun _ => rfl⟩

end HexagonV2.Scan
