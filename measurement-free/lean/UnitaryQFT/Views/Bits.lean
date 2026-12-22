import UnitaryQFT.Panels.Generate

/-! A data window is padded with zeros at the end of the last block. Its bits are wired directly to the three source registers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace ViewBits

open Probes Panels BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff

variable {N : ℕ}


def trim (w : ℕ) (f : ℕ → Bool) : Word w := ↑(Digits.fromBits w f)
def pack (w : ℕ) (X : Streams) : Views w := (trim w X.1,trim w X.2.1,trim w X.2.2)

theorem low_bit (f : ℕ → Bool) (hi : i < w) : bit (trim w f) i = f i := by
  rw [trim,bit_cast _ hi,Digits.fromBits_bit _ hi]

theorem pick (X : Streams) (j : Kind) (hi : i < w) :
    BitPairs.select (streams (pack w X)) j i = BitPairs.select X j i := by
  simp only [BitPairs.select,pack,streams,ite_apply,low_bit _ hi]

theorem window (v : Window p) (hs : v.s ≤ w) (ht : v.t ≤ w)
    (X Y : Streams) (x : Label p) :
    v.effect (streams (pack w X)) (streams (pack w Y)) x = v.effect X Y x := by
  unfold Window.effect ticket
  split
  · next hv =>
    simp only [BitPairs.valid,Bool.and_eq_true,decide_eq_true_eq] at hv
    rw [pick _ _ (hv.1.1.2.trans_le hs),pick _ _ (hv.1.2.trans_le ht)]
  · rfl

def extract (p : ℕ) (X : Streams) : Panels.Records (levelOf p) (2*size p) :=
  fun i => pack (2*size p) (offset (i.val*size p) X)

theorem restricted (X Y : Streams) (i : BitPairs.Local p) :
    localSum p (extract p X i) (extract p Y i) = shortSum p (Dyadic.wordWidth p) X Y i := by
  exact sum_congr rfl fun x _ => window (Window.localPart p)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) le_rfl _ _ x

theorem entire (X Y : Streams) :
    (∑ x : Label p, (Window.globalPart p).effect (streams (pack (2^p) X))
      (streams (pack (2^p) Y)) x) = longSum p (Dyadic.wordWidth p) X Y :=
  sum_congr rfl fun x _ => window (Window.globalPart p) le_rfl le_rfl X Y x

end ViewBits

end UnitaryQFT.Preprocessing.Wired
