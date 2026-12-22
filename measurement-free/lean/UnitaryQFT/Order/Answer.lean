import UnitaryQFT.Order.Headers

/-! A request with a nonzero answer has a matching header. Its last preceding header must have the same address, since the rows are sorted. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}


variable {x : Rows n q A} {v : Word q → A}

omit [Reg A] [Fintype A] [DecidableEq A] in
theorem address_sorted (hs : Monotone (countKey tag x)) :
    Monotone (fun i => (x i).1.val) := by
  intro i j hij
  have hh := hs hij
  simp only [countKey,tag_val] at hh
  dsimp only
  split_ifs at hh <;> omega

omit [Fintype A] [DecidableEq A] in
theorem match_before (hs : Monotone (countKey tag x)) (h : Supplied x v)
    (i : Fin n) (hi : v (x i).1 ≠ zeros A) :
    ∃ j, j ≤ i ∧ (x j).2.1 = false ∧ (x j).1 = (x i).1 := by
  by_cases hx : (x i).2.1 = false
  · exact ⟨i,le_rfl,hx,rfl⟩
  obtain ⟨j,hj,hk⟩ := h.2 i hi
  refine ⟨j,?_,hj,hk⟩
  by_contra! hji
  have ht := hs hji.le
  simp [countKey,tag_val,hj,hk,Bool.eq_true_of_not_eq_false hx] at ht

omit [Fintype A] [DecidableEq A] in
theorem scan_hit (hu : n = 2^u) (hs : Monotone (countKey tag x)) (h : Supplied x v)
    (i : Fin n) (hi : v (x i).1 ≠ zeros A) :
    agrees (x i) (scan skip u x i) = true := by
  obtain ⟨l,hl,hb,ha⟩ := match_before hs h i hi
  have ht : Within skip x i (2^u) l := ⟨hl,by rw [← hu];omega,hb⟩
  have hh := latest skip u x i
  have hj := hh.2 l ht
  obtain ⟨j,hj',he,hmax⟩ := hh.1 hj
  have h₁ := address_sorted hs (hmax _ ht)
  have h₂ := address_sorted hs (show j ≤ i from hj'.1)
  have hjk : (x j).1 = (x i).1 := by
    apply ZMod.val_injective
    dsimp only at h₁
    rw [ha] at h₁
    exact le_antisymm h₂ h₁
  rw [agrees,hj,he,hjk]
  simp

omit [Fintype A] [DecidableEq A] in
theorem swept (hu : n = 2^u) (hs : Monotone (countKey tag x)) (h : Supplied x v)
    (i : Fin n) : sweep u x i = v (x i).1 := by
  unfold sweep lookupAt
  split
  next hg =>
    simp only [agrees,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hg
    obtain ⟨j,hj,he,_⟩ := (latest skip u x i).1 hg.1
    rw [he,h.1 j hj.2.2,← hg.2,he]
  next hg =>
    symm
    by_contra hi
    exact hg (scan_hit hu hs h i hi)

end Order

end UnitaryQFT.Preprocessing.Wired
