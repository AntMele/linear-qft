import UnitaryQFT.Classical.TranslateWindow
import UnitaryQFT.Classical.Repeated

/-! Obtain the interval descriptions for every overlapping block call
in Section V directly from a block layout. This module treats only
the short transform calls. Local gates for padding and permutations
are separate instructions in the schedule. -/
namespace UnitaryQFT.Preprocessing.Translate.Overlap
open LinearQFT Schedule

variable {b n q L P : ℕ}

inductive Call (n P : ℕ) where
  | forward (w : Window n P)
  | backward (w : Window n P)

/-- At each step q is the width of the suffix after the first block.
When q exceeds b, the next pair and the repeated inverse block both
begin at wire q−b. We then proceed on that suffix. A final short pair
or a single block needs just one forward call. -/
def collect (n : ℕ) {b : ℕ} : {q L : ℕ} →
    LinearQFT.Blocks.Layout b q L → q ≤ n → List (Call n (2*b))
  | q, _, .last _ hs, _ =>
    [.forward (.input 0 q (by omega) (by omega))]
  | _, _, .more (q := q) _ tail, h =>
    if hq : q ≤ b then
      [.forward (.input 0 (b+q) (by omega) (by omega))]
    else
      .forward (.input (q-b) (2*b) (by omega) le_rfl) ::
      .backward (.input (q-b) b (by omega) (by omega)) ::
      collect n tail (by omega)

theorem count (s : LinearQFT.Blocks.Layout b q L) (h : q ≤ n) :
    (collect n s h).length = calls L := by
  induction s with
  | last => rw [collect]; rfl
  | @more q l hb t ih =>
    rw [collect]
    obtain ⟨hl,_,_,hlow,hhigh⟩ := t.dimensions
    split
    · have h1 : l = 1 := by
        by_contra he
        have : b ≤ (l-1)*b := Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [h1]; rfl
    · have hh : 1 < l := by
        by_contra he
        have : l*b ≤ b := by rw [show l = 1 by omega,one_mul]
        omega
      rw [List.length_cons,List.length_cons,ih]
      unfold calls
      omega

def step (a : ℕ) : Call n P → Step (P+a) (n+P+a)
  | .forward w => .forward (w.place a)
  | .backward w => .backward (w.place a)

def packet (a : ℕ) : Call n P → Packet (n+P+a)
  | .forward w => .fwd (w.pieces a)
  | .backward w => .inv (w.pieces a)

theorem describes (a : ℕ) (hn : 0 < n) (xs : List (Call n P)) :
    List.Forall₂ (Describes 3) (xs.map (packet a)) (xs.map (step a)) := by
  induction xs with
  | nil => exact .nil
  | cons u xs ih =>
    refine .cons ?_ ih
    cases u with
    | forward w => exact .fwd (w.maps a hn) le_rfl
    | backward w => exact .inv (w.maps a hn) le_rfl

theorem call_count (a : ℕ) (xs : List (Call n P)) :
    callCount (xs.map (step a)) = xs.length := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u <;> simp [step,callCount,ih]

theorem local_count (a : ℕ) (xs : List (Call n P)) :
    localCount (xs.map (step a)) = 0 := by
  induction xs with
  | nil => rfl
  | cons u xs ih => cases u <;> simp [step,localCount,ih]

theorem bound (s : LinearQFT.Blocks.Layout b n L) {G a : ℕ}
    (gs : List (Gate (2*b+a))) (hg : gs.length ≤ G*(2*b))
    (hw : n+2*b+a ≤ G*(n+b)) :
    let xs := collect n s le_rfl
    (deliver gs (xs.map (packet a))).1 = Binary.write (compile gs (xs.map (step a))) ∧
    (deliver gs (xs.map (packet a))).2 ≤ factor 3 G * ((n + calls L*(2*b)) * digits (n+b)) := by
  let xs := collect n s le_rfl
  have hn := s.dimensions.2.1
  have hN : 0 < n+2*b+a := by omega
  have hd := describes a hn xs
  refine ⟨(deliver_spec hN gs hd).1, translate_bound s hN hw hg ?_ ?_ hd⟩
  · rw [local_count]
    exact Nat.zero_le _
  · rw [call_count]
    exact (count s le_rfl).le

end UnitaryQFT.Preprocessing.Translate.Overlap
