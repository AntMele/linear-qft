import UnitaryQFT.Printer.SampleFlag

/-! The two passes through the draw register use its explicit width and the order used to prepare the sample. -/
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

theorem Codes.runFlag (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (fm : FastNat S m) (fk : FastNat S K)
    (fp : FastNat S p) (tp : Tiny S p) (h : ∀ i, Sampling.Budget (p i) (K i)) (hx : Codes S x) :
    Codes S (fun i => Slot.runFlag (A i) (m i) (h i) (x i)) := by
  unfold Slot.runFlag
  apply Codes.pre (Codes.verified fm fk fp tp h hx) _ (Order.draw fk fp) (fk.draw fp tp)
  · exact fun _ _ _ => rfl
  · exact ⟨fun _ _ x => (x.inr _).inr _⟩

theorem Generates.sample (A : S → Type) [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (fm : FastNat S m) (fk : FastNat S K)
    (fp : FastNat S p) (tp : Tiny S p) (h : ∀ i, Sampling.Budget (p i) (K i)) (hx : Codes S x)
    (hp : ∀ i, 4 ≤ p i) {v : S → ℕ} (hg : ∀ i, g i ≤ v i * 2^p i) :
    Generates S (fun i => (9*v i+10000000000)*2^p i)
      (fun i => Slot.once (A i) (m i) (h i) (x i)) := by
  have E := Codes.runFlag A fm fk fp tp h hx
  have V := E.plan.use (Generates.readFlag S) (orderFlags S) (.const S 3)
  apply ((V.packRight (Order.draw fk fp)).mean (fk.draw fp tp)).mono
  intro i
  have H := Slot.flag_bound (h i) (hp i) (hg i)
  have D := Slot.draw_bound (h i)
  have hpos : 0 < 2 ^ p i := by positivity
  simp only [Nat.add_mul, Nat.mul_assoc] at H ⊢
  omega

theorem FastNat.capacity (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Select.slots (p i)) := ((fp.two tp).div fp).succ

theorem FastNat.smallCut (fp : FastNat S p) :
    FastNat S (fun i => Select.cutoff (p i)) :=
  (FastNat.const S 6).mul (((FastNat.const S 2).log fp).add (.const S 2))

theorem Tiny.smallCut (tp : Tiny S p) : Tiny S (fun i => Select.cutoff (p i)) :=
  (Budget.product (Tiny.const S 6) (tp.add (Tiny.const S 2))).le fun _ =>
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self _ _) _)

theorem FastNat.quota (fp : FastNat S p) (tp : Tiny S p) :
    FastNat S (fun i => Select.quota (p i)) :=
  ((FastNat.const S 2).mul (fp.two tp)).div (fp.smallCut.two tp.smallCut)

structure DataAccess (S : Frame) (t : S → Digits.Data) (p s : S → ℕ) : Prop where
  long : DigitAccess S t p s (fun i => p i - s i)
  short : DigitAccess S t p (fun i => Select.cutoff (p i)) (fun i => Select.cutoff (p i))

theorem DataAccess.pull (q : DataAccess S t p s) (l : Along T S r) :
    DataAccess T (t ∘ r) (p ∘ r) (s ∘ r) := ⟨q.long.pull l,q.short.pull l⟩

theorem HasGraph.inverse (l : HasGraph S c.net.reader) (A : S → Type)
    [∀ i, Reg (A i)] [∀ i, Key (Pos (A i))] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (fm : FastNat S m) (fp : FastNat S p) (tp : Tiny S p)
    (fs : FastNat S s) (h : ∀ i, Slot.Fits c (p i) (s i)) (q : DataAccess S t p s) :
    Generates S (fun i => Slot.gates c*2^p i) (fun i => Slot.build (A i) (h i) (t i) (m i)) := by
  have H := fp.capacity tp
  have E := l.table (c:=c) q.long q.short H fp fs (tp.le (fun i => (h i).short))
    (fp.sub fs) (tp.le (fun i => Nat.sub_le ..)) fp.smallCut tp.smallCut (fp.quota tp)
    (fun i => (h i).split) (fun i => (h i).ready)
  exact Generates.sample A fm H fp tp (fun i => (h i).budget) E
    (fun i => (h i).large) (v:=fun _ => Digits.constant c) (fun _ => le_rfl)

end UnitaryQFT.Preprocessing.Wired.Printer
