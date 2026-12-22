import HexagonV2.Transport.Chain
import HexagonV2.Physical.Compose

/-!
# Port guesses with parallel verification

A script first distributes all guessed controls. It moves the data
while retaining a header for each board and finally reconstructs every
expected port in parallel. When chaining two scripts, the depths of
their first and last phases combine by taking a maximum.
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

variable {X Y Z Q M : Type} [Reg Q] [Reg M]

structure Script (X Y Q : Type) where
  W : Type
  H : Type
  [rw' : Reg W]
  [rh' : Reg H]
  [fw : Fintype W]
  [fh : Fintype H]
  [dw : DecidableEq W]
  [dh : DecidableEq H]
  grow : Q → W
  stage : X × W → Y × H
  check : H → Q × Q

attribute [instance] Script.rw' Script.rh' Script.fw Script.fh Script.dw Script.dh

namespace Script

def raw (P : Script X Y Q) (x : X) (z : Q) : Y × Q × Q :=
  let v := P.stage (x,P.grow z)
  (v.1,P.check v.2)

def Answers (P : Script X Y Q) (x : X) (y : Y) (mask guess : Q) : Prop :=
  ∀ z, (Fits (P.raw x z).2.1 (P.raw x z).2.2 z ↔ Fits mask guess z) ∧
    (Fits mask guess z → P.raw x z = (y,mask,guess))

def Cost [Reg X] [Reg Y] [DecidableEq X] [DecidableEq Y] [DecidableEq Q]
    (P : Script X Y Q) (g f d h : ℕ) : Prop :=
  ∃ g₁ g₂ g₃, g₁ + g₂ + g₃ ≤ g ∧
    Computes P.grow g₁ f ∧ Computes P.stage g₂ d ∧ Computes P.check g₃ h

def seq (P : Script X Y Q) (R : Script Y Z M) : Script X Z (Q × M) where
  W := P.W × R.W
  H := P.H × R.H
  grow z := (P.grow z.1,R.grow z.2)
  stage := chain P.stage R.stage
  check z :=
    let p := P.check z.1
    let r := R.check z.2
    ((p.1,r.1),(p.2,r.2))

def carry (P : Script X Y Q) (Z : Type) : Script (X × Z) (Y × Z) Q where
  W := P.W
  H := P.H
  grow := P.grow
  stage x :=
    let v := P.stage (x.1.1,x.2)
    ((v.1,x.1.2),v.2)
  check := P.check

theorem Answers.carry {P : Script X Y M} {x : X} {y : Y} {a z : M}
    (h : P.Answers x y a z) (v : Z) :
    (P.carry Z).Answers (x,v) (y,v) a z := by
  intro i
  exact ⟨(h i).1,fun hi => congrArg
    (fun p : Y × M × M => ((p.1,v),p.2)) ((h i).2 hi)⟩

def splice (v : Y × Q × Q) (w : Z × M × M) : Z × (Q × M) × Q × M :=
  (w.1,(v.2.1,w.2.1),(v.2.2,w.2.2))


omit [Reg Q] [Reg M] in
theorem raw_seq (P : Script X Y Q) (R : Script Y Z M) (x : X) (z : Q × M) :
    (P.seq R).raw x z = splice (P.raw x z.1) (R.raw (P.raw x z.1).1 z.2) := rfl

theorem Answers.seq {P : Script X Y Q} {R : Script Y Z M} {x : X} {y : Y} {z : Z}
    {v z₁ : Q} {w z₂ : M} (h : P.Answers x y v z₁) (k : R.Answers y z w z₂) :
    (P.seq R).Answers x z (v,w) (z₁,z₂) := by
  rintro ⟨i,j⟩
  have ha := h i
  have hb := k j
  rw [raw_seq]
  simp only [splice,fits_prod,Prod.mk.injEq]
  by_cases hi : Fits v z₁ i
  · rw [ha.2 hi]
    simp only [hi,true_and]
    exact ⟨hb.1,fun hj => by rw [hb.2 hj]; simp⟩
  · simp [ha.1,hi]

end Script


private def carryView (X Y Z : Type) : ((X × Y) × Z) ≃ ((X × Z) × Y) where
  toFun z := ((z.1.1,z.2),z.1.2)
  invFun z := ((z.1.1,z.2),z.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem carryView_layout (X Y Z : Type) [Reg X] [Reg Y] [Reg Z] :
    Wiring (carryView X Y Z) := by
  rintro ((k|k)|k)
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr k,fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩

private def repack (A B C D : Type) : ((A × B) × C × D) ≃ ((A × C) × B × D) where
  toFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem repack_layout (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (repack A B C D) := by
  rintro ((k|k)|(k|k))
  · exact ⟨Sum.inl (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl k),fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr k),fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr k),fun _ => rfl⟩


variable {X Y Z C M N Q : Type} [Reg X] [Reg Y] [Reg Z] [Reg C] [Reg M] [Reg N] [Reg Q]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype C] [Fintype M] [Fintype N] [Fintype Q]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq C] [DecidableEq M] [DecidableEq N]
  [DecidableEq Q] {g₁ g₂ d₁ d₂ f₁ f₂ h₁ h₂ : ℕ}

namespace Script

omit [Fintype X] [Fintype Y] [Fintype Q] in
theorem Cost.mono {P : Script X Y Q} (h : P.Cost g₁ f₁ d₁ h₁)
    (hg : g₁ ≤ g₂) (hf : f₁ ≤ f₂) (hd : d₁ ≤ d₂) (hh : h₁ ≤ h₂) :
    P.Cost g₂ f₂ d₂ h₂ := by
  obtain ⟨l,m,n,e,a,b,c⟩ := h
  exact ⟨l,m,n,e.trans hg,a.mono le_rfl hf,b.mono le_rfl hd,c.mono le_rfl hh⟩

omit [Fintype Q] in
theorem Cost.carry {P : Script X Y Q} (h : P.Cost g₁ f₁ d₁ h₁)
    (Z : Type) [Reg Z] [Fintype Z] [DecidableEq Z] :
    (P.carry Z).Cost (g₁+width Z*9) f₁ (max d₁ 9) h₁ := by
  obtain ⟨l,m,n,e,a,b,c⟩ := h
  have hh := ((b.tensor (Computes.copy Z)).input
    (carryView_layout X Z P.W)).output (carryView_layout Y P.H Z)
  exact ⟨l,m+width Z*9,n,by omega,a,hh,c⟩

theorem Cost.seq {P : Script X Y Q} {R : Script Y Z M}
    (h : P.Cost g₁ f₁ d₁ h₁) (k : R.Cost g₂ f₂ d₂ h₂) :
    (P.seq R).Cost (g₁+g₂) (max f₁ f₂) (d₁+d₂) (max h₁ h₂) := by
  obtain ⟨l,m,n,e,a,b,c⟩ := h
  obtain ⟨l',m',n',e',a',b',c'⟩ := k
  exact ⟨l+l',m+m',n+n',by omega,a.tensor a',chain_cost b b',
    (c.tensor c').output (repack_layout Q Q M M)⟩

end Script

end HexagonV2.Transport
