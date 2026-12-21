import UnitaryQFT.Classical.TranslateGate

/-! Three intervals suffice for a padded transform on contiguous data.
The lowest local indices can hold padding, the next ones hold data
and the rest hold any high padding followed by the scratch space.
Data wires are numbered from least significant to most significant. -/
namespace UnitaryQFT.Preprocessing.Translate

structure Window (n P : ℕ) where
  offset : ℕ
  width : ℕ
  lead : ℕ
  within : offset + width ≤ n
  fits : lead + width ≤ P

namespace Window
variable {n P : ℕ}

/-- The physical machine has n data wires, P wires reserved for padding
and a additional scratch wires. Data overwrite the middle interval of
the local layout and the corresponding padding wires are spectators. -/
def wire (w : Window n P) (i : ℕ) : ℕ :=
  if w.lead ≤ i ∧ i < w.lead+w.width then i-w.lead+w.offset else n+i

theorem limits (w : Window n P) (a : ℕ) (i : Fin (P+a)) :
    w.wire i < n+P+a := by
  have := w.within
  unfold wire
  split <;> omega

theorem injective (w : Window n P) : Function.Injective w.wire := by
  intro i j
  have := w.within
  unfold wire
  split_ifs <;> omega

def place (w : Window n P) (a : ℕ) : Fin (P+a) ↪ Fin (n+P+a) where
  toFun i := ⟨w.wire i,w.limits a i⟩
  inj' _ _ h := Fin.ext (w.injective (congrArg Fin.val h))

def pieces (w : Window n P) (a : ℕ) : Layout :=
  [⟨0,w.lead,n⟩,⟨w.lead,w.lead+w.width,w.offset⟩,
    ⟨w.lead+w.width,P+a,n+w.lead+w.width⟩]

theorem maps (w : Window n P) (a : ℕ) (hn : 0 < n) :
    Maps (w.place a) (w.pieces a) := by
  have h₁ := w.within
  have h₂ := w.fits
  constructor
  · have hh := ambient (show 0 < n+P+a by omega)
    intro u hu
    simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl | rfl | rfl <;> dsimp only <;> omega
  · intro i
    change index i.val (w.pieces a) = w.wire i.val
    simp only [pieces,index,wire]
    split_ifs <;> omega

/-- Input data occupy the high bits of the local QFT and output data
occupy its low bits. The two placements can differ only on these P wires. -/
def input (o s : ℕ) (ho : o+s ≤ n) (hs : s ≤ P) : Window n P :=
  ⟨o,s,P-s,ho,by omega⟩

def output (o s : ℕ) (ho : o+s ≤ n) (hs : s ≤ P) : Window n P :=
  ⟨o,s,0,ho,by omega⟩

theorem data (w : Window n P) (i : ℕ) (hi : i < w.width) :
    w.wire (w.lead+i) = w.offset+i := by
  simp only [wire]; split <;> omega

theorem scratch (w : Window n P) (i : ℕ) (hi : P ≤ i) : w.wire i = n+i := by
  have := w.fits
  simp only [wire]; split <;> omega

theorem cost (w : Window n P) (a : ℕ) (hn : 0 < n) (g : Gate (P+a)) :
    (send (n+P+a) (w.pieces a) g).1 = Binary.emit (Gate.relocate (w.place a) g) [] ∧
    (send (n+P+a) (w.pieces a) g).2 ≤ 256 * digits (n+P+a) := by
  have hN : 0 < n+P+a := by omega
  exact ⟨send_eq hN (w.maps a hn) g,send_cost hN _ _⟩

end Window

end UnitaryQFT.Preprocessing.Translate
