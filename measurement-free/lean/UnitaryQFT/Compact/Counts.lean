import UnitaryQFT.Compact.Paths

/-! One pass over the outgoing ports counts all marked neighbors. The counters have constant width because the right degrees are bounded. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}


def edgeOrder (m d : ℕ) := (Index.fin m).prod (Index.fin d)

theorem injective (hr : (graph a).Regular d) (i : Fin m) : Function.Injective (a i) := by
  have he : (univ.image (a i)).card = (univ : Finset (Fin d)).card := by
    rw [card_univ,Fintype.card_fin];exact hr i
  exact fun j k hjk => (card_image_iff.mp he) (mem_univ j) (mem_univ k) hjk

noncomputable def loads (a : Ports m n d) (w : ℕ) (x : Marks m) (j : Fin n) : Word w :=
  ↑(support x ∩ (graph a).row j).card

theorem loads_eq (hr : (graph a).Regular d) (w : ℕ) (x : Marks m) (j : Fin n) :
    (∑ e : Fin m × Fin d, if j = a e.1 e.2 then (if x e.1 then (1:Word w) else 0)
      else 0) = loads a w x j := by
  have hb (S : Finset (Fin m)) : (S.card : Word w) = ∑ i, if i ∈ S then 1 else 0 := by
    rw [sum_boole]; simp
  rw [Fintype.sum_prod_type,loads,hb]
  refine sum_congr rfl ?_
  intro i _
  simp only [mem_inter,active,Graph.mem_row]
  by_cases hj : j ∈ (graph a).col i
  · obtain ⟨l,hl⟩ := (memCol ..).mp hj
    rw [sum_eq_single l]
    · simp [hj,hl]
    · exact fun k _ hk => if_neg (fun e => hk (injective hr i (e.symm.trans hl.symm)))
    · simp
  · have hh (k : Fin d) : j ≠ a i k := fun he => hj ((memCol ..).mpr ⟨k,he.symm⟩)
    simp [hj,hh]

def bitWire (w : ℕ) (i : Fin m) : Read (Marks m) (Word w) :=
  fun j => if (j : Fin w).val = 0 then .inr (i,()) else .inl false

theorem reads_bit (w : ℕ) (i : Fin m) : Reads (bitWire w i)
    (fun x : Marks m => if x i then (1:Word w) else 0) := by
  intro x j
  change bit (if x i then (1:Word w) else 0) (j:Fin w).val = _
  have hh (k : ℕ) := bit_cast k (j:Fin w).isLt
  have hd : atBit x (i,()) = x i := rfl
  by_cases he : x i = true
  · rw [if_pos he,← Nat.cast_one,hh]
    by_cases hz : (j:Fin w).val = 0 <;> simp [bitWire,hd,he,hz]
    obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hv,Nat.testBit_succ]
    simp
  · rw [if_neg he,← Nat.cast_zero,hh]
    by_cases hz : (j:Fin w).val = 0 <;> simp [bitWire,hd,he,hz]

def countCode (w : ℕ) (a : Ports m n d) (hr : (graph a).Regular d) :
    Code (loads a w) (m*d*(133*w+1)) := by
  let e := edgeOrder m d
  let dest (t : Fin m × Fin d) := a t.1 t.2
  let u := distribute w e dest (fun t => bitWire w t.1)
  refine ⟨u,?_,distribute_cost ..⟩
  convert distribute_has e dest (fun t => reads_bit w t.1) using 1
  funext x j
  exact (loads_eq hr w x j).symm

end Compact

end UnitaryQFT.Preprocessing.Wired
