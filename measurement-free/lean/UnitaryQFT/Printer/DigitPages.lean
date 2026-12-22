import UnitaryQFT.Printer.SampleAverage
import UnitaryQFT.Printer.GraphBank

/-! Two finite pages per inverse. Each entry reads one sign and at most one magnitude bit from a coefficient or the common argument. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open BitPlans Wired.Order Compact Select
variable {S T U : Frame} {r : T → S}
  {m n k a b g h d s w q p u v : S → ℕ} {c : Compact.Machine} {j : ∀ i, Fin (m i)}
open Unary Sampling Reciprocal Slot
variable {K P : S → ℕ} {i₀ : ∀ i, Fin (K i)}
  {f : ∀ i, Slot.Reader (K i) (p i)} {x : ∀ i, Code (f i) (g i)}
variable {A : S → Type} [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {t : S → Digits.Data}

structure Page where
  data : Array ℕ

namespace Page

def fill (n : ℕ) (f : Fin n → ℕ) : Page := ⟨Array.ofFn f⟩

def atIndex (v : Page) (j : ℕ) : ℕ := if h : j < v.data.size then v.data[j] else 0

@[simp] theorem at_fill (n : ℕ) (f : Fin n → ℕ) (j : Fin n) :
    (fill n f).atIndex j.val = f j := by
  simp [fill,atIndex,j.isLt]

def digits (t : Digits.Data) (p a b : ℕ) : Page :=
  fill (2^(3+(a+b))) fun j => (Digits.tableBit t p a b (asWord j)).toNat

theorem digits_size (t : Digits.Data) (p a b : ℕ) :
    (digits t p a b).data.size = 2^(3+(a+b)) := by simp [digits,fill]

/-- The slot in the prepared bank is odd. The even slots serve the graph program. -/
def Loaded (S : Frame) (slot : ℕ) (v : S → Page) : Prop :=
  ∀ i j, S.bank i (2*slot+1) j = (v i).atIndex j

theorem Loaded.pull {u : S → Page} {d : ℕ} (h : Loaded S d u) (l : Along T S r) :
    Loaded T d (u ∘ r) := by
  intro i j
  rw [← l.tables]
  exact h _ _

theorem Loaded.digits {d : ℕ}
    (h : Loaded S d (fun i => Page.digits (t i) (p i) (a i) (b i))) :
    DigitAccess S t p a b := by
  constructor
  intro T r l j hj
  apply FastNat.bool
  have E : (fun i => T.bank i (2*d+1) (j i).val) =
      fun i => (Digits.tableBit (t (r i)) (p (r i)) (a (r i)) (b (r i)) (asWord (j i))).toNat := by
    funext i
    rw [h.pull l]
    simp only [Function.comp_apply,Page.digits,at_fill]
  rw [← E]
  apply (FastNat.const T _).read hj.val
  rw [E]
  exact (FastNat.const T 1).bits.le (fun i => Bool.toNat_le _)

end Page

structure TwoPages where
  large : Page
  small : Page

namespace TwoPages

def fill (t : Digits.Data) (p s : ℕ) : TwoPages :=
  ⟨Page.digits t p s (p-s), Page.digits t p (Select.cutoff p) (Select.cutoff p)⟩

def Stored (S : Frame) (d : ℕ) (v : S → TwoPages) : Prop :=
  Page.Loaded S d (fun i => (v i).large) ∧ Page.Loaded S (d+1) (fun i => (v i).small)

theorem access {d : ℕ} (h : Stored S d (fun i => fill (t i) (p i) (s i))) :
    DataAccess S t p s := ⟨h.1.digits,h.2.digits⟩

def entries (w : TwoPages) := w.large.data.size + w.small.data.size

theorem entry_bound (t : Digits.Data) {p s : ℕ} (h : Slot.Fits c p s) :
    (fill t p s).entries ≤ 16*2^p := by
  have hw : 3+(Select.cutoff p+Select.cutoff p)+2 ≤ 3+(s+(p-s))+2 :=
    (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans h.ready.short
  have E : s+(p-s) = p := h.split.symm
  have L := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3+(Select.cutoff p+Select.cutoff p) ≤ 3+p by omega)
  simp only [fill,entries,Page.digits_size,E]
  rw [pow_add 2 3 p] at L ⊢
  norm_num at L ⊢
  omega

end TwoPages

end UnitaryQFT.Preprocessing.Wired.Printer
