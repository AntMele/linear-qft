import UnitaryQFT.Compact.Reverse

/-! Extra input slots carry a zero mark. We can drop those slots after undoing the route. -/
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

open LinearQFT.Expanders


open Code

def liftAt (z : Fin m → Bool) (j : Fin n) :=
  if h : j.val < m then z ⟨j.val,h⟩ else false

def pad (n : ℕ) (x : Records m w) : Records n w :=
  (liftAt x.1,fun j => if h : j.val < m then x.2 ⟨j.val,h⟩ else 0)

def cut (h : m ≤ n) (y : Words n b) : Words m b :=
  fun i => y (Fin.castLE h i)

theorem padded (h : m ≤ n) (x : Records m w) :
    Preserves (b:=b) x (pad n x) (cut h) := by
  let f (i : Active x.1) : Active (pad n x).1 :=
    ⟨Fin.castLE h i.val,by simp [pad,liftAt,i.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      exact Subtype.ext (Fin.ext (congrArg (fun z => z.val.val) hij))
    · intro j
      have hh := j.property
      change liftAt x.1 j.val = true at hh
      unfold liftAt at hh
      split at hh
      · exact ⟨⟨_,hh⟩,Subtype.ext (Fin.ext rfl)⟩
      · contradiction
  refine ⟨Equiv.ofBijective f hf,fun i => ⟨?_,fun _ => rfl⟩⟩
  change (pad n x).2 (Fin.castLE h i.val) = _
  simp [pad]

theorem pad_count (z : Marks m) (n : ℕ) :
    (support (liftAt z (n:=n))).card ≤ (support z).card := by
  let f : Fin n → ℕ := Fin.val
  rw [← card_image_of_injective _ (Fin.val_injective (n:=m)),
    ← card_image_of_injective (support (liftAt z (n:=n))) (Fin.val_injective (n:=n))]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  have hx := (active _ _).mp hj
  unfold liftAt at hx
  split at hx
  · exact mem_image.mpr ⟨_,(active ..).mpr hx,rfl⟩
  · contradiction

def padCode (m n w : ℕ) : Code (pad (m:=m) (w:=w) n) (6*(n+n*w)) := by
  let r : Read (Records m w) (Records n w) :=
    fun p => Sum.elim
      (fun j => if h : j.1.val < m then .inr (.inl (⟨j.1.val,h⟩,j.2)) else .inl false)
      (fun j => if h : j.1.val < m then .inr (.inr (⟨j.1.val,h⟩,j.2)) else .inl false) p
  refine read (r:=r) ?_ (order n w)
  rintro x (⟨j,l⟩|⟨j,l⟩)
  · by_cases h : j.val < m
    · simp only [r,Sum.elim_inl,dif_pos h,Sum.elim_inr]
      change liftAt x.1 j = _
      rw [liftAt,dif_pos h];rfl
    · simp only [r,Sum.elim_inl,dif_neg h]
      exact (show liftAt x.1 j = false by simp [liftAt,h])
  · by_cases h : j.val < m
    · simp only [r,Sum.elim_inr,dif_pos h]
      change bit ((pad n x).2 j) l.val = _
      simp only [pad,dif_pos h];rfl
    · simp only [r,Sum.elim_inr,dif_neg h,Sum.elim_inl]
      change bit ((pad n x).2 j) l.val = false
      simp [pad,h,bit]

def cutCode (h : m ≤ n) (b : ℕ) : Code (cut (b:=b) h) (6*(m*b)) :=
  read (r:=fun j => Sum.inr (Fin.castLE h j.1,j.2)) (fun _ _ => rfl) ((Index.fin m).bits b)

def liftCode (m n : ℕ) : Code (liftAt (m:=m) (n:=n)) (6*n) := by
  refine read (r:=fun j => if h : j.1.val < m then .inr (⟨j.1.val,h⟩,j.2)
    else .inl false) ?_ (lineOrder n)
  rintro x ⟨i,l⟩
  by_cases h : i.val < m
  · simp only [dif_pos h,Sum.elim_inr]
    change liftAt x i = _
    rw [liftAt,dif_pos h];rfl
  · simp only [dif_neg h,Sum.elim_inl]
    exact (show liftAt x i = false by simp [liftAt,h])

end Compact

end UnitaryQFT.Preprocessing.Wired
