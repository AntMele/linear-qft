import UnitaryQFT.Printer.TableDigits
import UnitaryQFT.Slot.Build

/-! Successive doublings print all the thresholds used by the prefix test. -/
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

theorem Codes.unaryBlock (fb : FastNat S b) (tb : Tiny S b)
    {j : ∀ i, Fin (2^(b i+1))} (hj : Fast S j) :
    Codes S (fun i => Unary.block (b i) (j i)) := by
  have E : Fast S (fun i => Unary.paired (j i)) :=
    .byValue (hj.val.mod (fb.two tb))
  apply Codes.branch (P:=fun i => (j i).val < 2 ^ b i) (hj.val.ltTwo fb)
  · intro T r l h
    simp only [Unary.block,h,↓reduceDIte]
    apply Codes.same
    exact (Codes.wire ((Fast.trivial T).inl _)).disj
      (Codes.wire (((E.pull l).pair (Fast.trivial T)).inr _))
  · intro T r l h
    simp only [Unary.block,h,↓reduceDIte]
    apply Codes.same
    apply Codes.weaken
    exact (Codes.wire ((Fast.trivial T).inl _)).meet
      (Codes.wire (((E.pull l).pair (Fast.trivial T)).inr _))

theorem Codes.unaryLayer (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => Unary.layer (b i)) := by
  unfold Unary.layer
  apply Codes.vector (Indexing.fin (fb.succ.two (tb.inc))) (.const S 111)
  exact fun l _ j => Codes.unaryBlock (fb.pull l) (tb.pull l.toOver) j

theorem Codes.unaryHigh (fb : FastNat S b) :
    Codes S (fun i => Unary.highBit (b i)) := by
  unfold Unary.highBit Codes Code.read
  exact Plans.fromRead (orderBool _) (.const S 1)
    ⟨fun l _ _ => ((fb.pull l).fin (fun _ => Nat.lt_succ_self _)).inr _⟩

theorem Codes.unaryMask (fb : FastNat S b) (tb : Tiny S b) :
    Codes S (fun i => Unary.mask (b i)) := by
  have G := (FastNat.const S 10000).mul (fb.two tb)
  apply Codes.iterate (z:=fun _ j => Unary.mask j)
    (u:=fun _ j => wordOrder j) (v:=fun _ j => Code.lineOrder (2^j))
    fb tb G.bits (fun _ _ h => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) h)) (Budget.id S _)
  · intro T r l j fj hj
    have H := fj.two ((tb.pull l.toOver).le hj)
    exact ⟨fj, orderWord _, H, Order.flags H⟩
  · simp only [Unary.mask]
    apply Codes.weaken
    unfold Codes Code.read
    exact Plans.fromRead (Order.flags (.const S 1)) (.const S 1)
      ⟨fun _ _ _ => (Fast.fixed _ false).inl _⟩
  · intro T r l j fj hj prev
    simp only [Unary.mask]
    apply Codes.weaken
    apply Codes.same
    have tj := (tb.pull l.toOver).le (y:=j) (fun i => (hj i).le)
    have H := fj.two tj
    have x := prev.pre (Map.resize fj.succ j) (orderWord j) fj
      (fun i => widened (j i+1) (j i))
    exact ((Codes.unaryHigh fj).both x).thenDo (Codes.unaryLayer fj tj)
      ((orderBool _).join (Order.flags H) (.const T 1)) ((FastNat.const T 1).add H)

end UnitaryQFT.Preprocessing.Wired.Printer
