import UnitaryQFT.Panels.Together

/-! The two tests average to the product of the grouped phases, one factor per selected pair. In particular, overlapping data windows require no extra factors. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Panels

open Probes BitPairs Aligned BitPlans BitPlans.Code Order Routing Drawing Compact
variable {p q b a w t s d m n g k i j F u r l : ℕ} {A B I : Type}
  {c : Compact.Machine}
attribute [local irreducible] Aligned.depthOf BitPairs.size Select.smallWidth Select.cutoff


open Sampling Multiplicity

abbrev Records (u w : ℕ) := Fin (2^u) → Views w
abbrev Choices (c : Machine) (u d p : ℕ) := Tape (rows c u) d (Label p)
def prepare (c : Machine) (d : ℕ) (x : ListOf (2^u) p) (V : Records u w) :=
  issue c (fieldCodec w) u d (x,V)
noncomputable def evaluation (c : Machine) (x : ListOf (2^u) p)
    (X Y : Records u w) (t : Choices c u d p) :=
  test true (prepare c d x X,t) * test false (prepare c d x Y,t) /
    (2:ℂ)^amount (prepare c d x X,t)

noncomputable def localSum (p : ℕ) (X Y : Views w) := ∑ x, paired p (X,Y) x

theorem experiment (c : Machine) (h : SizePlan p u l d)
    {x : ListOf (2^u) p} (hx : degree x ≤ Select.slots p)
    (X Y : Records u w) :
    avg (evaluation (d:=d) c x X Y) =
      (∏ i, localSum p (X i) (Y i) ^ values x i) / (2:ℂ)^(labelCost p * degree x) := by
  let z : BatchRows (2^u) p (Both w) := (x,fun i => (X i,Y i))
  have hl := Aligned.same c (joint w) (fieldCodec w) h (z:=z) hx Prod.fst
  have hr := Aligned.same c (joint w) (fieldCodec w) h (z:=z) hx Prod.snd
  have he : evaluation (d:=d) c x X Y = Aligned.sample
      (issue c (joint w) u d z) (paired p) :=
    funext (fun t => together hl hr t)
  rw [he,distribution h.positive h.depth (issued c (joint w) h (z:=z) hx)]
  have hs (i : Fin (2^u)) : avg (paired p (z.2 i)) =
      localSum p (X i) (Y i) / (2:ℂ)^labelCost p := by
    rw [avg,label_card,Nat.cast_pow,Nat.cast_ofNat];rfl
  simp only [hs,div_pow,prod_div_distrib,prod_pow_eq_pow_sum,←pow_mul]
  rw [←mul_sum]
  rfl

theorem count_eq (c : Machine) (h : SizePlan p u l d)
    {x : ListOf (2^u) p} (hx : degree x ≤ Select.slots p)
    (X : Records u w) (t : Choices c u d p) :
    count (prepare c d x X,t) = degree x :=
  Aligned.number h.positive h.depth (issued c (fieldCodec w) h (z:=(x,X)) hx)

theorem bound (c : Machine) (h : SizePlan p u l d)
    {x : ListOf (2^u) p} (hx : degree x ≤ Select.slots p)
    (X : Records u w) (t : Choices c u d p) :
    amount (prepare c d x X,t) ≤ degree x * 2^p :=
  (charge_le _).trans_eq (by rw [count_eq c h hx])

theorem minimum (c : Machine) (h : SizePlan p u l d)
    {x : ListOf (2^u) p} (hx : degree x ≤ Select.slots p)
    {X : Records u w} {t : Choices c u d p}
    (ht : test true (prepare c d x X,t) ≠ 0) :
    128*p*degree x ≤ amount (prepare c d x X,t) := by
  have he := charge_min ht
  rwa [count_eq c h hx] at he

end Panels

end UnitaryQFT.Preprocessing.Wired
