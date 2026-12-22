import UnitaryQFT.Strips.Error
import UnitaryQFT.Select.Split

/-! Draw points independently from the whole grid. Exactly one ordering of each subset passes the increasing-order test. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Strips

open Calibration Exact
open scoped Real
variable {x y m n p k j h s b d t r a l : ℕ}

open Digits
noncomputable section

open scoped Classical

variable {A : Type} [Fintype A]

def arranged (s : Finset A) (key : A → ℕ) (u : Fin j → A) : Prop :=
  (∀ i, u i ∈ s) ∧ StrictMono (key ∘ u)

theorem arrangements (s : Finset A) {key : A → ℕ} (ht : Function.Injective key) (j : ℕ) :
    (univ.filter (arranged (j:=j) s key)).card = s.card.choose j := by
  rw [←card_image_of_injective s ht,←card_powersetCard]
  refine card_bij (fun u _ => univ.image (key ∘ u)) ?_ ?_ ?_
  · intro u hu
    obtain ⟨hs,hm⟩ := (mem_filter.mp hu).2
    refine mem_powersetCard.mpr ⟨?_,by rw [card_image_of_injective _ hm.injective,card_univ,
      Fintype.card_fin]⟩
    exact image_subset_iff.mpr fun i _ => mem_image_of_mem key (hs i)
  · intro f hf g hg he
    have h₁ := (mem_filter.mp hf).2.2
    have h₂ := (mem_filter.mp hg).2.2
    have he' : key ∘ f = key ∘ g := by
      rw [←h₁.range_inj h₂,←Set.image_univ,←Set.image_univ]
      simpa using congrArg (fun u : Finset ℕ => (u:Set ℕ)) he
    exact funext fun i => ht (congrFun he' i)
  · intro v hv
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hv
    have hh (i : Fin j) := mem_image.mp (hs (orderEmbOfFin_mem v he i))
    choose u hu he' using hh
    have hf : key ∘ u = v.orderEmbOfFin he := funext he'
    refine ⟨u,mem_filter.mpr ⟨mem_univ _,hu,?_⟩,?_⟩
    · rw [hf];exact (v.orderEmbOfFin he).strictMono
    · exact (congrArg (fun f => univ.image f) hf).trans (image_orderEmbOfFin_univ _ _)

abbrev Grid (s t : ℕ) := Word s × Word t

def number (a : Grid s t) := (joinWord a.1 a.2).val

theorem number_inj (s t : ℕ) : Function.Injective (number (s:=s) (t:=t)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ hh
  have he : joinWord a b = joinWord c d := ZMod.val_injective _ hh
  exact Prod.ext (by simpa using congrArg (Select.upper s t) he)
    (by simpa using congrArg (Select.lower s t) he)

def interval (x : Word s) := univ.filter (fun i : Word s => i.val < x.val)
def box (x : Word s) (y : Word t) := interval x ×ˢ interval y

theorem interval_card (x : Word s) : (interval x).card = x.val := by
  unfold interval
  rw [card_filter,Series.Parts.word_sum (fun i => if i < x.val then (1:ℕ) else 0),←sum_filter]
  have he : (range (2^s)).filter (· < x.val) = range x.val := by
    ext j; simp;have := ZMod.val_lt x;omega
  rw [he,sum_const,card_range,smul_eq_mul,mul_one]

theorem probability (x : Word s) (y : Word t) (j : ℕ) :
    (∑ u : Fin j → Grid s t, if arranged (box x y) number u then (1:ℂ) else 0) /
      (Fintype.card (Fin j → Grid s t):ℂ) = mass (s+t) (x.val*y.val) j := by
  rw [sum_boole,arrangements _ (number_inj _ _),box,card_product,interval_card,interval_card]
  simp [Grid,mass,pow_add]

end

end Strips

end UnitaryQFT.Preprocessing.Wired
