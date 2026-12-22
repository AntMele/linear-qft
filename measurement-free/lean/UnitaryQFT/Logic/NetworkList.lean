import UnitaryQFT.Logic.Sums

/-! Print the encoders in both directions. The budget counts the additions and includes the words used to connect consecutive layers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Batch Encoding
set_option synthInstance.maxSize 2048

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {s a b : ℕ}

structure Net (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] where
  go : ∀ s, Plan (V I s) (V J s)
  back : ∀ s, Plan (V J s) (V I s)

namespace Net

def fee (s : ℕ) := 133*s+1

structure Prints (c : Net I J) (A : Matrix J I ℤ) (a : ℕ) : Prop where
  arithmetic : Batch.Both A a
  direct : ∀ s, (c.go s).Computes (applyWords A)
  transpose : ∀ s, (c.back s).Computes (applyWords Aᵀ)
  first : ∀ s, (c.go s).Cost (a*fee s)
  second : ∀ s, (c.back s).Cost (a*fee s)

def link (e : Index J) (c : Net I J) (t : Net J K) : Net I K where
  go s := (c.go s).chain (e.bits s) (t.go s)
  back s := (t.back s).chain (e.bits s) (c.back s)

variable {A : Matrix J I ℤ} {B : Matrix K J ℤ} {c : Net I J} {t : Net J K}

theorem Prints.mono (hc : c.Prints A a) (h : a ≤ b) : c.Prints A b :=
  ⟨hc.arithmetic.mono h,hc.direct,hc.transpose,
    fun s => (hc.first s).mono (Nat.mul_le_mul_right _ h),
    fun s => (hc.second s).mono (Nat.mul_le_mul_right _ h)⟩

theorem Prints.link (hc : c.Prints A a) (ht : t.Prints B b) (e : Index J) :
    (c.link e t).Prints (B*A) (a+b+e.count) := by
  refine ⟨(hc.arithmetic.seq ht.arithmetic).mono (by omega),?_,?_,?_,?_⟩
  · intro s
    rw [show applyWords (s:=s) (B*A) = fun v => applyWords B (applyWords A v)
      from funext (Encoding.apply_mul B A)]
    exact (hc.direct s).chain (ht.direct s) _
  · intro s
    rw [transpose_mul,show applyWords (s:=s) (Aᵀ*Bᵀ) = fun v =>
      applyWords Aᵀ (applyWords Bᵀ v) from funext (Encoding.apply_mul Aᵀ Bᵀ)]
    exact (ht.transpose s).chain (hc.transpose s) _
  · intro s
    apply ((hc.first s).chain (ht.first s) (e.bits s)).mono
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.mul_le_mul_left e.count (show s ≤ fee s by unfold fee;omega)
    omega
  · intro s
    apply ((ht.second s).chain (hc.second s) (e.bits s)).mono
    rw [Nat.add_mul,Nat.add_mul]
    have := Nat.mul_le_mul_left e.count (show s ≤ fee s by unfold fee;omega)
    omega

end Net

end UnitaryQFT.Preprocessing.Wired
