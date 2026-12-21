import UnitaryQFT.Series.Flags

/-! The only input to the circuit builder is a reversible implementation of the three flags. The Hadamards, the phase gates and the three calls are explicit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Series

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny
open scoped Real Classical
variable {A : Type} {s m t k d K : ℕ}


open Inner
variable [Reg A] [Fintype A] [DecidableEq A] {a g : ℕ}

def flagOrder : Pos Flag ≃ Fin 3 := joinOrder Code.bitsTwo boolOrder

def bitsUsed (s t m : ℕ) :=
  1+(m+(2^m*(t+t)+(2^m*(logSize s+6)+2^m*(logSize s+6))+32*s))

def locOrder (t K : ℕ) : Pos (Locations t K) ≃ Fin (K*(t+t)) :=
  arrOrder (Equiv.refl _) (bothOrder t)

def digitOrder (s K : ℕ) :
    Pos (Digits s K) ≃ Fin (K*(logSize s+6)+K*(logSize s+6)) :=
  Arguments.pairOrder (Index.fin _) _

def dataOrder (s t K : ℕ) :
    Pos (Data s t K) ≃ Fin (K*(t+t)+(K*(logSize s+6)+K*(logSize s+6))) :=
  joinOrder (locOrder t K) (digitOrder s K)

def drawOrder (s t m : ℕ) : Pos (Draw s t m) ≃ Fin (bitsUsed s t m) :=
  joinOrder boolOrder (joinOrder (wordOrder m)
    (joinOrder (dataOrder s t (2^m)) (wordOrder (32*s))))

abbrev Program (A : Type) [Reg A] (s t m : ℕ) := Plan (A × Draw s t m) Flag

def once (v : Program A s t m) :=
  Payloads.averageOver (drawOrder s t m) (v.use flagOrder readFlag)

def build (e : Pos A ≃ Fin a) (v : Program A s t m) :=
  amplifyList e (once v)

variable {v : Program A s t m} {p : Parts A t}

def gates (s t m g : ℕ) := 891*(9*g+515+3+9*bitsUsed s t m)+129

omit [Fintype A] [DecidableEq A] in
theorem build_size (e : Pos A ≃ Fin a) (h : v.Cost g) :
    Size (build e v) (gates s t m g) :=
  (Payloads.over_size (Plan.use_size h readFlag_size flagOrder) (drawOrder s t m)).amplifyList e

theorem once_has (h : v.Computes (label p)) :
    Has (once v) (diagonal (p.outcome s m)) := by
  have hh := Payloads.over_has (h.diag readFlag_has flagOrder) (drawOrder s t m)
  have he : Fintype.card (Draw s t m) = 2^bitsUsed s t m :=
    (Fintype.card_congr (word (drawOrder s t m))).trans (card_word _)
  convert hh using 1
  congr 1
  funext x
  simp only [Parts.outcome,he,Nat.cast_pow,Nat.cast_ofNat,label_eq]

theorem build_has (e : Pos A ≃ Fin a) (h : v.Computes (label p)) (hp : p.Enough s m d) :
    Approx (build e v) (fun x => turn (p.value x)) (30/(2:ℝ)^(4*s)) := by
  have hh := once_has h
  refine ⟨_,poly_has e hh,fun x => ?_⟩
  have hu : ‖p.outcome s m x‖ ≤ 1 := by simpa using entry_small hh e x x
  exact (poly_close hu (norm_turn _) (p.accuracy hp x)).trans_eq (by ring)

end Series

end UnitaryQFT.Preprocessing.Wired
