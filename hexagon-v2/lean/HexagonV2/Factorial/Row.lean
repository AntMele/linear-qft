import HexagonV2.Factorial.Adjacent

/-!
# The two lists in a ranked row

A row contains the degree, the length of the extra comparison list and
the rank of the row in its group. The two lists can end in different
rows. A pair is checked exactly when the later endpoint is active.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Scan
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
  {c q b d s t u w h H : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- Group degree, filler length and rank, in that order. -/
abbrev Header (p : ℕ) := Word p × Word p × Word p

/-- Uniform keys, proposed thresholds and independent draws. -/
abbrev Draws (p H : ℕ) :=
  (Fin H → Word (5*p)) × (Fin H → Word p) × (Fin H → Word p)

abbrev Row (p H : ℕ) := Header p × Draws p H

def position (a : Header p) (i : Fin H) := a.2.2.val*H + i.val

def primary (a : Header p) (i : Fin H) := position a i < a.1.val

def filler (a : Header p) (i : Fin H) := position a i < a.2.1.val

def localOK (x : Row p H) : Prop :=
  (∀ i : Fin H, filler x.1 i →
    (x.2.2.1 i).val < x.1.1.val ∧ (x.2.2.2 i).val < (x.2.2.1 i).val) ∧
  ∀ i l : Fin H, i.val + 1 = l.val →
    (primary x.1 l → (x.2.1 i).val < (x.2.1 l).val) ∧
    (filler x.1 l → (x.2.2.1 i).val ≤ (x.2.2.1 l).val)

/-- Applied to two consecutive ranks of one group, in increasing order. -/
def bridgeOK (z : Row p H × Row p H) : Prop :=
  ∀ i l : Fin H, i.val + 1 = H → l.val = 0 →
    (primary z.2.1 l → (z.1.2.1 i).val < (z.2.2.1 l).val) ∧
    (filler z.2.1 l → (z.1.2.2.1 i).val ≤ (z.2.2.2.1 l).val)

abbrev Sample (p : ℕ) := Word (5*p) × Word p × Word p
abbrev Status (p : ℕ) := (Bool × Bool) × Word p
abbrev Slot (p : ℕ) := Status p × Sample p

def status (a : Header p) (i : Fin H) : Status p :=
  ((decide (primary a i), decide (filler a i)), a.1)

def slot (x : Row p H) (i : Fin H) : Slot p :=
  (status x.1 i, x.2.1 i, x.2.2.1 i, x.2.2.2 i)

def single (x : Slot p) : Bool :=
  if x.1.1.2 then decide (x.2.2.1.val < x.1.2.val ∧ x.2.2.2.val < x.2.2.1.val) else true

/-- Two active bits and the two words needed for the adjacent comparison. -/
abbrev Endpoint (p : ℕ) := (Bool × Bool) × Word (5*p) × Word p
abbrev Ends (p : ℕ) := Endpoint p × Endpoint p

def point (x : Slot p) : Endpoint p := (x.1.1, x.2.1, x.2.2.1)

def checkPair (z : Endpoint p × Endpoint p) : Bool :=
  decide ((z.2.1.1 = true → z.1.2.1.val < z.2.2.1.val) ∧
          (z.2.1.2 = true → z.1.2.2.val ≤ z.2.2.2.val))

def connects (z : Slot p × Slot p) : Bool := checkPair (point z.1, point z.2)

def ends (hH : 0 < H) (x : Row p H) : Ends p :=
  (point (slot x ⟨0,hH⟩), point (slot x ⟨H-1,by omega⟩))

def link (z : Ends p × Ends p) : Bool := checkPair (z.1.2, z.2.1)

theorem local_iff (x : Row p H) :
    localOK x ↔ (∀ i, single (slot x i) = true) ∧ adjacent connects (slot x) := by
  simp [localOK, adjacent, connects, checkPair, point, single, slot, status, imp_iff_not_or]

theorem link_iff (hH : 0 < H) (x y : Row p H) :
    link (ends hH x, ends hH y) = true ↔ bridgeOK (x,y) := by
  let i : Fin H := ⟨H-1,by omega⟩
  let l : Fin H := ⟨0,hH⟩
  have he : link (ends hH x, ends hH y) = true ↔
      (primary y.1 l → (x.2.1 i).val < (y.2.1 l).val) ∧
      (filler y.1 l → (x.2.2.1 i).val ≤ (y.2.2.1 l).val) := by
    simp [link, ends, checkPair, point, slot, status, i, l, imp_iff_not_or]
  rw [he]
  constructor
  · intro hx a b ha hb
    rw [show a = i by apply Fin.ext; simp only [i]; omega, show b = l from Fin.ext hb]
    exact hx
  · exact fun hb => hb i l (by simp only [i]; omega) rfl

end HexagonV2.Factorial
