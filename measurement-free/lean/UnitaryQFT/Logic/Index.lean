import UnitaryQFT.Logic.Use
import UnitaryQFT.Encoding.Network

/-! A register order is part of the executable input. In particular there is no enumeration of functions over a word register. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

structure Index (I : Type) where
  count : ℕ
  name : Fin count ≃ I

namespace Index

variable {I J : Type} (e : Index I) (f : Index J)

def fin (n : ℕ) : Index (Fin n) := ⟨n,Equiv.refl _⟩

def sum : Index (I ⊕ J) := ⟨e.count+f.count,
    finSumFinEquiv.symm.trans (Equiv.sumCongr e.name f.name)⟩

def prod : Index (I × J) := ⟨e.count*f.count,
    finProdFinEquiv.symm.trans (Equiv.prodCongr e.name f.name)⟩

def bits [Fintype I] [DecidableEq I] (s : ℕ) :
    Pos (I → Word s) ≃ Fin (e.count*s) := arrOrder e.name (wordOrder s)

theorem card [Fintype I] : Fintype.card I = e.count := by
  rw [← Fintype.card_congr e.name,Fintype.card_fin]

end Index

variable {A B I J : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

@[inline] def glueRead : Read ((I → A) × (J → A)) (I ⊕ J → A) :=
  fun i => Sum.elim (fun l => .inr (.inl (l,i.2))) (fun l => .inr (.inr (l,i.2))) i.1

@[inline] def remapRead (v : J → I) : Read (I → A) (J → A) :=
  fun i => .inr (v i.1,i.2)

theorem reads_glue (I J A : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Reg A] : Reads glueRead (fun z : (I → A) × (J → A) => Sum.elim z.1 z.2) := by
  rintro _ ⟨(i|j),b⟩ <;> rfl

theorem reads_remap (v : J → I) (A : Type) [Reg A] :
    Reads (remapRead v) (fun x : I → A => x ∘ v) := fun _ _ => rfl

end UnitaryQFT.Preprocessing.Wired
