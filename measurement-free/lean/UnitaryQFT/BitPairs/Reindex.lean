import UnitaryQFT.BitPairs.Indices

/-! The omitted word pairs and the admissible bit positions give two ways of indexing the same terms. Quotients recover the words and remainders recover their bit positions. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


theorem unique {j k : PairIndex q r} (h : positions j = positions k) : j = k := by
  obtain ⟨hl,hr⟩ := Prod.mk.inj h
  have hh := (bounds j).2
  have hk := (bounds k).2
  have hx : right j = right k := by omega
  have hj := narrow j
  have ht := narrow k
  rcases j with ⟨⟨a,b⟩,s,t⟩
  rcases k with ⟨⟨a',b'⟩,s',t'⟩
  change q*b.val+s.val = q*b'.val+s'.val at hl
  change q*a.val+t.val = q*a'.val+t'.val at hx
  have ha : a = a' := Fin.ext ((divide hj).symm.trans
    ((congrArg (· / q) hx).trans (divide ht)))
  have hb : b = b' := Fin.ext ((divide s.isLt).symm.trans
    ((congrArg (· / q) hl).trans (divide s'.isLt)))
  subst a' b'
  have hs : s = s' := Fin.ext (Nat.add_left_cancel hl)
  have he : t = t' := Fin.ext (Nat.add_left_cancel hx)
  subst s' t'
  rfl

theorem decompose (x q : ℕ) : q*(x/q)+x%q=x := by rw [add_comm,Nat.mod_add_div]

theorem covers (he : q/2+q/2=q) (hq : 0 < q)
    (hi : i < q*r) (hj : j < q*r) (h : skipped q i j = true) :
    ∃ k : PairIndex q r, k.1.1.val+k.1.2.val+2 ≤ r ∧ positions k = (i,j) := by
  let v := q*r-1-j
  have hv : v < q*r := by unfold v;omega
  have ha : v/q < r := (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])
  have hb : i/q < r := (Nat.div_lt_iff_lt_mul hq).mpr (by rwa [mul_comm])
  have hs := Nat.mod_lt i hq
  have ht := Nat.mod_lt v hq
  have hu : q*(v/q)+v%q < q*r := by rwa [decompose]
  have hw := (skipped_iff (b:=i/q) he hq hs ht hu).mp (by
    rw [decompose,decompose,show q*r-1-v = j by unfold v;omega];exact h)
  let k : PairIndex q r := ⟨(⟨v/q,ha⟩,⟨i/q,hb⟩),⟨i%q,hs⟩,⟨v%q,hw.2⟩⟩
  refine ⟨k,hw.1,?_⟩
  change (q*(i/q)+i%q,q*r-1-(q*(v/q)+v%q)) = _
  rw [decompose,decompose,show q*r-1-v = j by unfold v;omega]

theorem reindex (he : q/2+q/2=q) (hq : 0 < q) (f : ℕ → ℕ → ℂ) :
    (∑ i ∈ range (q*r), ∑ z ∈ range (q*r), if skipped q i z then f i z else 0) =
    ∑ k : PairIndex q r, if k.1.1.val+k.1.2.val+2 ≤ r then
      f (output k) (q*r-1-right k) else 0 := by
  rw [←sum_product',←sum_filter,←sum_filter]
  symm
  apply sum_bij (fun k _ => positions k)
  · intro j hj
    have hh := bounds j
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hh.1,mem_range.mpr ?_⟩,
      (included he hq j).mpr (mem_filter.mp hj).2⟩
    change q*r-1-right j < q*r;omega
  · intro a _ b _ hab;exact unique hab
  · rintro ⟨i,j⟩ h
    obtain ⟨hv,ht⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp hv
    obtain ⟨k,hk,hz⟩ := covers he hq (mem_range.mp hi) (mem_range.mp hj) ht
    exact ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩,hz⟩
  · intros;rfl

end BitPairs

end UnitaryQFT.Preprocessing.Wired
