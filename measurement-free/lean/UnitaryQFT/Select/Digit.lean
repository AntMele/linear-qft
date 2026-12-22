import UnitaryQFT.Select.Charge

/-! Within the chosen word, the low address bits select a single digit. We test every offset of this short word in parallel. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


abbrev InWord (m d : ℕ) := Addresses m d × Words m (2^d)

def digit (z : InWord m d) (i : Fin m) :=
  bit (z.2 i) (z.1 i).val

def possible (i : Fin m) (l : Fin (2^d)) (z : InWord m d) :=
  decide ((z.1 i).val = l.val) && bit (z.2 i) l.val

theorem decoded (z : InWord m d) (i : Fin m)
    [Decidable (∀ l, possible i l z = false)] :
    (!decide (∀ l, possible i l z = false)) = digit z i := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_forall,Bool.not_eq_false]
  constructor
  · rintro ⟨l,h⟩
    simp only [possible,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [digit,h.1];exact h.2
  · exact fun h => ⟨asIndex (z.1 i),by simp [possible,asIndex];exact h⟩

def oneDigit (d : ℕ) (i : Fin m) :
    Code (fun z : InWord m d => digit z i) (700000*2^d*(d+1)) := by
  let c (l : Fin (2^d)) := ((eqConst d l.val).pre
    (r:=fun j => Sum.inr (Sum.inl (i,j))) (u:=fun z : InWord m d => z.1 i)
    (fun _ _ => rfl) (wordOrder d)).meet (wire (A:=InWord m d) (Sum.inr (i,l)))
  refine ((noneSet (Index.fin (2^d)) (v:=possible i) c).inv.same
    (v:=fun z => digit z i) (fun z => @decoded _ _ z i (Fintype.decidableForallFintype))).weaken ?_
  simp only [Index.fin]
  have ht : 0 < 2^d := by positivity
  generalize 2^d = t at ht ⊢
  ring_nf;omega

def digitCode (m d : ℕ) :
    Code (digit (m:=m) (d:=d)) (m*(9*(700000*2^d*(d+1))+7)) :=
  vector (Index.fin m) (v:=fun i z => digit z i) (oneDigit d)

theorem Fits.digitSize (h : Fits c m p d q v) :
    m*(9*(700000*2^d*(d+1))+7) ≤ 6300007*2^p := by
  have hd := h.split
  have hm := (Nat.le_add_left _ _).trans h.count
  have he : m*(d+1) ≤ 2^q := by
    refine (Nat.mul_le_mul hm ?_).trans h.few
    exact (show d+1 ≤ p+2 by omega).trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
  have ht : m ≤ 2^p :=
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < d+1)).trans he).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  calc
    _ = 6300000*(m*(d+1)*2^d)+7*m := by ring
    _ ≤ 6300000*2^p+7*2^p := Nat.add_le_add (Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_right _ he).trans_eq h.volume)) (Nat.mul_le_mul_left _ ht)
    _ = _ := by ring

end Select

end UnitaryQFT.Preprocessing.Wired
