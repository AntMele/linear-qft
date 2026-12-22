import HexagonV2.Lookup.Trace
import HexagonV2.Marks.Tree

/-!
# Guessing a sparse table

The tree chooses its occupied positions. A payload is fixed exactly
when its position is occupied. Every other payload is replaced by
zeros, leaving its coin register unconstrained.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

abbrev Rolls (T : Tree k c) (A : Type) := T.Coins × (Fin (2^k) → A)

def drawMask (T : Tree k c) (x : Table A (2^k)) : Rolls T A :=
  (T.mask (flags x),fun i => pin (x i).1 A)

def drawExpected (T : Tree k c) (x : Table A (2^k)) : Rolls T A :=
  (T.expected (flags x),fun i => (x i).2)

def draw (T : Tree k c) (z : Bool × Rolls T A) :
    Table A (2^k) × Bool × Rolls T A :=
  let v := T.decode (z.1,z.2.1)
  (fun i => (v.1 i,keep (v.1 i,z.2.2 i)),v.2.2,v.2.1,fun i => pin (v.1 i) A)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem busy_live (x : Table A n) : busy x = live (flags x) := by
  apply Bool.eq_iff_iff.mpr
  rw [busy_eq,live,decide_eq_true_eq]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem draw_clean (T : Tree k c) (z : Bool × Rolls T A) : Canonical (draw T z).1 := by
  intro i
  simp only [draw,keep]
  intro hi
  simp [hi]

omit [Fintype A] [DecidableEq A] in
theorem draw_complete (T : Tree k c) (x : Table A (2^k)) (r : Rolls T A)
    (hx : Canonical x) (h : Fits (drawMask T x) (drawExpected T x) r) :
    draw T (busy x,r) = (x,true,drawMask T x) := by
  obtain ⟨hb,hp⟩ := fits_prod.mp h
  have he := T.correct (flags x) (busy x) r.1 (busy_live x) hb
  simp only [draw,he,drawMask,flags]
  refine Prod.ext (funext fun i => Prod.ext rfl ?_) rfl
  change keep ((x i).1,r.2 i) = (x i).2
  have hi : (x i).1 = true → r.2 i = (x i).2 := fits_pin.mp (fits_array.mp hp i)
  cases hv : (x i).1
  · simp [keep,hx i hv]
  · simp [keep,hi hv]

omit [Fintype A] [DecidableEq A] in
theorem draw_valid (T : Tree k c) (x : Table A (2^k)) (r : Rolls T A)
    (h : (draw T (busy x,r)).1 = x) (hv : (draw T (busy x,r)).2.1 = true) :
    Fits (drawMask T x) (drawExpected T x) r := by
  have he : (T.decode (busy x,r.1)).1 = flags x := congrArg flags h
  have ht := ((T.valid _ _ _).mp ⟨he,hv⟩).2
  refine fits_prod.mpr ⟨ht,fits_array.mpr fun i => fits_pin.mpr ?_⟩
  have hp := congrArg Prod.snd (congrFun h i)
  intro hi
  change (x i).1 = true at hi
  change r.2 i = (x i).2
  simpa only [draw,keep,he,flags,hi,if_true] using hp

omit [Fintype A] [DecidableEq A] in
theorem draw_fixed (T : Tree k c) (x y : Table A (2^k)) (h : Same x y) :
    drawMask T x = drawMask T y := by
  have he : flags x = flags y := funext h
  exact Prod.ext (congrArg T.mask he) (funext fun i => congrArg (fun b => pin b A) (h i))

omit [Fintype A] [DecidableEq A] in
theorem draw_price (T : Tree k c) (x : Table A (2^k)) :
    price (drawMask T x) ≤ (2*k+width A)*population x := by
  rw [drawMask,price_prod,add_mul]
  refine Nat.add_le_add (by rw [population_eq]; exact T.price_le _) ?_
  rw [price_array,population,mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun i _ => by rw [price_pin]; split <;> simp

end HexagonV2.Lookup
