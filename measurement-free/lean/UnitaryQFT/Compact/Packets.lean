import UnitaryQFT.Compact.Transmit

/-! The validity bit and the payload travel along the same edge. An output receives a validity bit precisely when a sender chose it. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


abbrev Words (m w : ℕ) := Fin m → Word w
abbrev Records (m w : ℕ) := Marks m × Words m w

def dest (a : Ports m n d) (e : Fin m × Fin d) := a e.1 e.2

def busy (a : Ports m n d) (p : Edges m d) (j : Fin n) :=
  bit (transmit Prod.fst (dest a) (p,fun _ => (1:Word 1)) j) 0

def send (a : Ports m n d) (p : Edges m d) (v : Words m w) :=
  transmit Prod.fst (dest a) (p,v)

def back (a : Ports m n d) (p : Edges m d) (v : Words n w) :=
  transmit (dest a) Prod.fst (p,v)

def move (a : Ports m n d) (k : ℕ) (x : Records m w) : Records n w :=
  let p := paths a k x.1
  (busy a p,send a p x.2)

variable {e : Fin m × Fin d} {j : Fin n}

theorem occupied (he : paths a k x e = true) :
    busy a (paths a k x) (dest a e) = true := by
  rw [busy,delivered _ he (fun _ h => receiver he h)]
  exact (by decide : bit (1:Word 1) 0 = true)

theorem origin (hj : busy a (paths a k x) j = true) :
    ∃ e, paths a k x e = true ∧ dest a e = j := by
  by_contra! h
  have hh : transmit Prod.fst (dest a) (paths a k x,fun _ => (1:Word 1)) j = 0 := by
    refine sum_eq_zero fun e _ => ?_
    cases he : paths a k x e with
    | false => simp [message,he]
    | true => simp [Ne.symm (h e he)]
  simp [busy,hh] at hj

theorem busy_bound (a : Ports m n d) (k : ℕ) (x : Marks m) :
    (support (busy a (paths a k x))).card ≤ (support x).card := by
  let S := univ.filter (fun e => paths a k x e = true)
  have he : support (busy a (paths a k x)) ⊆ S.image (dest a) := by
    intro j hj
    obtain ⟨e,he,rfl⟩ := origin ((active ..).mp hj)
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩
  apply (card_le_card he).trans
  apply card_image_le.trans
  apply card_le_card_of_injOn Prod.fst
  · intro e h
    exact (active ..).mpr (source (mem_filter.mp h).2)
  · intro e he v hv ht
    exact sender (mem_filter.mp he).2 (mem_filter.mp hv).2 ht

theorem at_output (v : Words m w) (he : paths a k x e = true) :
    send a (paths a k x) v (dest a e) = v e.1 :=
  delivered _ he (fun _ h => receiver he h)

theorem at_input (v : Words n w) (he : paths a k x e = true) :
    back a (paths a k x) v e.1 = v (dest a e) :=
  delivered _ he (fun _ h => sender he h)

end Compact

end UnitaryQFT.Preprocessing.Wired
