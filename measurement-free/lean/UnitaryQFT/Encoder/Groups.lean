import UnitaryQFT.Encoder.Choose
import UnitaryQFT.Phases.Construction

/-! Place the first encoder in the first of six groups, leaving the other rows zero. The second encoder acts on the entire padded output. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

def groupIndex {R : Type} (e : Index R) : Index (Groups R) :=
  (Index.fin 3).prod ((Index.mk 2 finTwoEquiv).prod e)

def span (r : Reader) (n : ℕ) := output r (n+n)+(n+n)
abbrev Row (r : Reader) (n : ℕ) := Groups (Fin (span r n))

def rowsOf (r : Reader) (n : ℕ) : Index (Row r n) := groupIndex (Index.fin _)

def spread (r : Reader) (n : ℕ) : Fin (output r (n+n)) ↪ Row r n where
  toFun i := (0,false,Fin.castAdd (n+n) i)
  inj' := by
    intro x y he
    exact Fin.ext (congrArg (fun z : Row r n => z.2.2.val) he)

def layerCap (r : Reader) := 12*(cap r + 1)
def totalCap (r : Reader) := (cap r + 1)*layerCap r

theorem rowCount (r : Reader) {n : ℕ} (hn : 0 < n) :
    2*n ≤ (rowsOf r n).count ∧ (rowsOf r n).count ≤ layerCap r*n := by
  change 2*n ≤ 3*(2*span r n) ∧ 3*(2*span r n) ≤ layerCap r*n
  have he := output_le r (show 0 < n+n by omega)
  rw [Nat.mul_add] at he
  rw [layerCap,mul_assoc,add_mul,one_mul,span]
  omega

variable {I : Type} [Fintype I] [DecidableEq I]

def first (r : Reader) (e : Index I) : Net (I ⊕ I) (Row r e.count) :=
  let v := Index.fin (output r (e.count+e.count))
  (build r (e.sum e)).link v (Net.inject v (spread r e.count))

abbrev Extra (r : Reader) (n : ℕ) := Fin (output r (rowsOf r n).count)

def second (r : Reader) (n : ℕ) : Net (Row r n) (Extra r n) := build r (rowsOf r n)

theorem first_prints (K : Seed) (e : Index I) (hn : 0 < e.count) :
    let r := standard K
    ∃ G H : Matrix (Row r e.count) I ℤ,
      (first r e).Prints (encoder G H) (layerCap r * e.count) ∧ Distance (rate K) (encoder G H) ∧
        ∀ i, i.2.1 = true → ∀ k, G i k = 0 ∧ H i k = 0 := by
  let r := standard K
  let n := e.count
  have h : 0 < n+n := by omega
  obtain ⟨A,hA,hD⟩ := build_prints K (e.sum e) h
  change Matrix (Fin (output r (n+n))) (I ⊕ I) ℤ at A
  let v := Index.fin (output r (n+n))
  let P := Batch.padding (spread r n) * A
  let G := Matrix.of fun j i => P j (Sum.inl i)
  let H := Matrix.of fun j i => P j (Sum.inr i)
  have he : encoder G H = P := by ext j i; cases i <;> rfl
  refine ⟨G,H,?_,?_,?_⟩
  · rw [he]
    apply (hA.link (Net.inject_prints v (spread r n)) v).mono
    change cap r*(n+n)+output r (n+n)+output r (n+n) ≤ layerCap r*n
    have hu := output_le r h
    rw [Nat.mul_add] at hu ⊢
    rw [layerCap,mul_assoc,add_mul,one_mul]
    omega
  · rw [he]
    intro x hx
    rw [show P = Batch.padding (spread r n) * A from rfl,← mulVec_mulVec,wt_padding]
    exact hD x hx
  · intro j hj k
    have hne (i : Fin (output r (n+n))) : spread r n i ≠ j := by
      intro heq
      rw [← heq] at hj
      contradiction
    simp [G,H,P,Matrix.mul_apply,Batch.padding,hne]

end Encoder

end UnitaryQFT.Preprocessing.Wired
