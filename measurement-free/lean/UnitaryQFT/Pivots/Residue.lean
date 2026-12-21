import UnitaryQFT.Pivots.Route

/-! Each residue class has at most d inputs, ordered by quotient. The inverse lookup tests whether the last block is complete. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse
set_option synthInstance.maxSize 8192

namespace Pivots

variable {I J R O K : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype O] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq R] [DecidableEq O] [DecidableEq K]
  {n d m s a b l : ℕ}

namespace Route

variable (p : Route O J d)

def cell (n : ℕ) (j : Fin m) (k : Fin d) : Option (Fin n) :=
  if h : j.val+m*k.val < n then some ⟨_,h⟩ else none

theorem cell_eq (hm : 0 < m) (j : Fin m) (k : Fin d) (o : Fin n) :
    cell n j k = some o ↔ o.val%m = j.val ∧ o.val/m = k.val := by
  have he : cell n j k = some o ↔ j.val + m*k.val = o.val := by
    unfold cell
    split
    · simp [Fin.ext_iff]
    · simp; omega
  rw [he]
  constructor
  · intro h
    rw [← h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt,Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt j.isLt,zero_add]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,g⟩
    rw [← h,← g,Nat.mod_add_div]

def modulo (hm : 0 < m) (hn : n ≤ d*m) : Route (Fin n) (Fin m) d where
  send o := ⟨o.val%m,Nat.mod_lt _ hm⟩
  rank o := ⟨o.val/m,(Nat.div_lt_iff_lt_mul hm).mpr (o.isLt.trans_le hn)⟩
  find := cell n
  spec := by
    intro j k o
    rw [cell_eq hm,Fin.ext_iff,Fin.ext_iff]

omit [Fintype O] [Fintype J] [DecidableEq O] in
theorem load (p : Route O J d) (S : Finset O) :
    S.card ≤ (S.image p.send).card * d := by
  classical
  let e (o : O) := (p.send o,p.rank o)
  have he : Function.Injective e :=
    fun _ _ h => p.unique (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hs : S.image e ⊆ S.image p.send ×ˢ (univ : Finset (Fin d)) := by
    rintro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_univ _⟩
  simpa only [card_image_of_injective S he,card_product,card_univ,Fintype.card_fin] using
    card_le_card hs

end Route

end Pivots

end UnitaryQFT.Preprocessing.Wired
