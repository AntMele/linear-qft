import UnitaryQFT.Inner.Pieces
import UnitaryQFT.Inner.Batch

/-! Every bit in the short batch is either zero or a copy of an input bit. Aligning the last pieces requires no arithmetic gates. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

variable {w h n : ℕ}

def address (w k : ℕ) : Bool ⊕ Fin w :=
  if hk : k < w then .inr ⟨k,hk⟩ else .inl false

theorem address_read (x : Word w) (k : ℕ) :
    bit x k = Sum.elim id (atBit x) (address w k) := by
  by_cases hk : k < w
  · rw [address,dif_pos hk];rfl
  · rw [address,dif_neg hk,bit_high x (le_of_not_gt hk)];rfl

def pieceWire (w h i : ℕ) : Read (Word w) (Word (2*h)) := fun j =>
  if j.val < h then address w (j.val+h*i) else .inl false

def windowWire (w h i : ℕ) : Read (Word w) (Word (2*h)) := fun j =>
  let t := leftShift w h i
  if t ≤ j.val then address w (j.val-t+lowCount w h i) else .inl false

theorem piece_read (w h i : ℕ) : Reads (pieceWire w h i) (piece h i) := by
  intro x j
  change Fin (2*h) at j
  rw [at_word,piece,bit_cast _ j.isLt,part_val,wordDigit,←pow_mul,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hj : j.val < h
  · simpa only [pieceWire,if_pos hj,decide_eq_true hj,Bool.true_and] using
      address_read x (j.val+h*i)
  · simp [hj,pieceWire]

theorem window_read (w h i : ℕ) : Reads (windowWire w h i) (window h i) := by
  intro x j
  change Fin (2*h) at j
  rw [at_word,window,bit_cast _ j.isLt,Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases hj : leftShift w h i ≤ j.val
  · simpa only [windowWire,if_pos hj,decide_eq_true hj,Bool.true_and] using
      address_read x (j.val-leftShift w h i+lowCount w h i)
  · simp [hj,windowWire]

def wires (w h n : ℕ) : Read (Shift w) (Input (Fin n) (2*h)) :=
  Sum.elim (fun j => Sum.map id Sum.inl (pieceWire w h j.1.val j.2))
    (fun j => Sum.map id Sum.inr (windowWire w h j.1.val j.2))

theorem wires_read (w h n : ℕ) : Reads (wires w h n) (pieces h n) := by
  rintro ⟨x,y⟩ (⟨i,j⟩|⟨i,j⟩)
  · change atBit (piece h i.val x) j = _
    rw [piece_read w h i.val x j]
    simp only [wires,Sum.elim_inl]
    cases pieceWire w h i.val j <;> rfl
  · change atBit (window h i.val y) j = _
    rw [window_read w h i.val y j]
    simp only [wires,Sum.elim_inr]
    cases windowWire w h i.val j <;> rfl

variable {z : Setup} {C j : ℕ} {X : Bootstrap.ProductList}

@[noinline] def major (w : ℕ) (u : z.Room n (2*h)) (j : ℕ) (X : Bootstrap.ProductList) (k : ℕ) :=
  pullList (A:=Shift w) (B:=Input (Fin n) (2*h)) (Arguments.pairOrder (Index.fin n) (2*h)) (wires w h n)
    (z.short (s:=2*h) (Index.fin n) u j X k)

theorem major_size (w : ℕ) (u : z.Fits n (2*h)) (hx : Inner.Sized X (2*h) C) (j k : ℕ) :
    Size (major w u.toRoom j X k) ((z.shortFactor C j+98)*n*(2*h+1)) := by
  apply (pullList_size (Setup.short_size (i:=Index.fin n) u hx j k)
    (Arguments.pairOrder (Index.fin n) _) (wires w h n)).mono
  simp only [Index.fin]
  ring_nf
  omega

theorem major_has (w : ℕ) (u : z.Fits n (2*h)) (hx : X.Fits (2*h) C)
    (hj : Good C j) (hd : ∃ t, 2*h = 2^t) :
    ∃ k < 2^(z.precision n (2*h)), Approx (major w u.toRoom j X k)
      (ideal ∘ pieces h n) (60/2^(z.precision n (2*h))) := by
  obtain ⟨k,hk,he⟩ := Setup.short_has (i:=Index.fin n) u hx hj hd
  exact ⟨_,hk,he.project _ (wires_read w h n)⟩

end Inner

end UnitaryQFT.Preprocessing.Wired
