import UnitaryQFT.Inner.Combine

/-! Scale the first argument when padding the product. In the exported list the first two registers have the order used by the classical simulator. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch BitPlans
open Encoding.Sparse Pivots
set_option synthInstance.maxSize 8192

namespace Inner

open Series Product.Cyclic.Fixed
variable {w h n t m s : ℕ}


noncomputable def extendPair (w : ℕ) (u : Shift s) : Shift w :=
  (scaled w s u.1.val,(u.2.val:Word w))

def extendRead (s w : ℕ) : Read (Shift s) (Shift w) :=
  Sum.elim (fun i => Sum.map id Sum.inl (Arguments.padWire s w i))
    (fun j => Sum.map id Sum.inr (address s j.val))

theorem extend_read (s w : ℕ) : Reads (extendRead s w) (extendPair w) := by
  rintro ⟨x,y⟩ (i|i)
  · change atBit (scaled w s x.val) i = _
    rw [Arguments.padWire_read s w x i]
    simp only [extendRead,Sum.elim_inl]
    cases Arguments.padWire s w i <;> rfl
  · change bit (y.val:Word w) i.val = _
    rw [bit_cast _ i.isLt]
    change bit y i.val = _
    rw [address_read]
    simp only [extendRead,Sum.elim_inr]
    cases address s i.val <;> rfl

theorem extended (hs : s ≤ w) (u : Shift s) :
    χ ((extendPair w u).1*(extendPair w u).2) = χ (u.1*u.2) := by
  rw [extendPair]
  simp only [χ_scaled_mul hs,ZMod.natCast_zmod_val]

theorem layout (x y : Word s) (a : ℕ) :
    config (bothOrder s) a (x,y) = Seed.pairBits (s+s+a) x y := by
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := (bothOrder s).surjective i
    rw [config,Equiv.symm_apply_apply,Sum.elim_inl,Equiv.symm_apply_apply]
    cases j with
    | inl j => exact (Seed.pair_left (by omega : 2*s ≤ s+s+a) x y j).symm
    | inr j => exact (Seed.pair_right (by omega : 2*s ≤ s+s+a) x y j).symm
  | inr i =>
    rw [config,Equiv.symm_apply_apply,Sum.elim_inr]
    exact (Seed.pair_clean x y (Fin.natAdd (s+s) i) (by simp;omega)).symm

def exportList (s : ℕ) (c : Circuit (Shift w)) : Bootstrap.ProductList :=
  let v := pullList (bothOrder w) (extendRead s w) c
  ⟨s+s+v.aux,compile v (bothOrder s)⟩

theorem export_size {c : Circuit (Shift w)} {g : ℕ}
    (hs : s ≤ w) (h : Size c (g*w)) :
    let a := exportList s c
    2*s ≤ a.width ∧ a.width ≤ (g+100)*w ∧ a.gates.length ≤ (g+100)*w := by
  let v := pullList (bothOrder w) (extendRead s w) c
  have hh : Size v (g*w+49*(w+w)) := pullList_size h _ _
  have := hh.space
  have := hh.compile (bothOrder s)
  change 2*s ≤ s+s+v.aux ∧ s+s+v.aux ≤ _ ∧ (compile v (bothOrder s)).length ≤ _
  rw [add_mul]
  omega

theorem export_error {c : Circuit (Shift w)} {a : ℝ} (hs : s ≤ w)
    (h : Approx c (fun u => χ (u.1*u.2)) a) (x y : Word s) :
    ‖Seed.diagonal s (exportList s c).gates x y - χ (x*y)‖ ≤ a := by
  obtain ⟨f,hf,he⟩ := h.project (bothOrder w) (extend_read s w)
  let v := pullList (bothOrder w) (extendRead s w) c
  have hh := congrArg (fun U : Sq (Shift s) => U (x,y) (x,y)) (hf.compile (bothOrder s))
  simp only [submatrix_apply,layout,diagonal_apply_eq] at hh
  change ‖run (compile v (bothOrder s)) (Seed.pairBits _ x y) (Seed.pairBits _ x y) - χ (x*y)‖ ≤ a
  rw [show run (compile v (bothOrder s)) (Seed.pairBits _ x y) (Seed.pairBits _ x y) = f (x,y) from hh]
  simpa only [Function.comp_apply,extended hs] using he (x,y)

end Inner

end UnitaryQFT.Preprocessing.Wired
