import UnitaryQFT.Small.Guess
import UnitaryQFT.Inner.Residual
import UnitaryQFT.Product.LabelLinear
import UnitaryQFT.Product.TicketExponent

/-! Reuse one short list to read every requested position in a block. All addresses may repeat. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}


abbrev Query (w t m : ℕ) := Word m × Data w t (2^m)
abbrev Bounds (d : ℕ) := (Word d × Word d) × (Word d × Word d) × Word d × Word d
abbrev Tape (h : ℕ) := (Word h × Word h) × Word (128*h) × Word (32*h)
abbrev Slice (w h t m : ℕ) := (Query w t m × Bounds (14+2*t)) × Tape h

def peek (x : Word h) (z : Fin K → Word t) := fun i => bit x ((z i).val % h)

private def offsets (a q : ℕ) (z : Fin K → Word t) (i : Positions (2^a) q) :=
  if hi : i.val < K then Lookup.low a (z ⟨i.val,hi⟩) else 0

private theorem offsets_proj (a q : ℕ) : Projection (offsets (K:=K) (t:=t) a q) := by
  rintro ⟨i,j⟩
  by_cases hi : i.val < K
  · have hh := ((Lookup.low_proj t a).comp (get_proj (⟨i.val,hi⟩ : Fin K))) j
    simpa only [offsets,hi,dif_pos,at_array] using hh
  · exact .inl ⟨false,fun z => by simp [offsets,hi]⟩

theorem peek_cost {C : ℕ} (ht : ∃ a : ℕ, h = 2^a) (hn : K ≤ degree h (paperWidth h))
    (hr : Computes (readAt (s:=h) (q:=paperWidth h)) (C*h))
    {X : Type} [Reg X] {z : X → Fin K → Word t} {x : X → Word h}
    (hx : Projection x) (hz : Projection z) :
    Computes (fun v => peek (x v) (z v)) (C*h) := by
  obtain ⟨a,rfl⟩ := ht
  have hc := hr.pre (projPair hx ((offsets_proj a _).comp hz))
  have hp : Projection (fun z : Positions (2^a) (paperWidth (2^a)) → Bool =>
      z ∘ Fin.castLE hn) := fun p => .inr ⟨(Fin.castLE hn p.1,p.2),fun _ => rfl⟩
  convert hc.map hp using 1
  funext v i
  simp [readAt,addressBit,offsets,peek,Lookup.low_val]

def hit (l u j : ℕ) : Prop := l ≤ j ∧ j < u

instance (l u j : ℕ) : Decidable (hit l u j) := by unfold hit; infer_instance

abbrev Window (d : ℕ) := Word d × Word d

def inside (r : Window d) (i : Word t) := hit r.1.val r.2.val i.val

instance (r : Window d) (i : Word t) : Decidable (inside r i) := by unfold inside; infer_instance

theorem below_cost {X : Type} [Reg X] {x : X → Word a} {y : X → Word b}
    (hx : Projection x) (hy : Projection y) (ha : a ≤ d) (hb : b ≤ d) :
    Computes (fun v => decide ((x v).val < (y v).val)) (1000*(d+1)) := by
  have hc := ((ExactWord.field hy hb).sub (ExactWord.field hx ha)).test 1
  convert hc.mono (by omega : _ ≤ 1000*(d+1)) using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem inside_cost {X : Type} [Reg X] {x : X → Word t} {r : X → Window d}
    (hx : Projection x) (hr : Projection r) (ht : t ≤ d) :
    Computes (fun v => decide (inside (r v) (x v))) (2100*(d+1)) := by
  have hc := (below_cost hx (Projection.fst.comp hr) ht le_rfl).negate.conjunction
    (below_cost hx (Projection.snd.comp hr) ht le_rfl)
  convert hc.mono (by omega : _ ≤ 2100*(d+1)) using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [inside,hit]

end Small

end UnitaryQFT.Preprocessing.Wired
