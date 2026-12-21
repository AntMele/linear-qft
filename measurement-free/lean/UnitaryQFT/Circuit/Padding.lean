import UnitaryQFT.Circuit.Routing

/-! Section III. A single P-qubit implementation suffices for all widths
s ≤ P. The padding qubits are part of the shared work register. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Blocks LinearQFT.Circuit

variable {A B E D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B]
  [DecidableEq B] [Reg E] [Fintype E] [DecidableEq E] [Reg D] [Fintype D] [DecidableEq D]
  {g h a : ℕ} {d : ℝ} {U V : Sq A} {z : E}

def Realized (U : Sq A) (z : E) (g a : ℕ) (d : ℝ) : Prop :=
  ∃ W : Sq (A × E), Routed W g a ∧ Near (W * init A z) (init A z * U) d

namespace Realized

theorem mono (hu : Realized U z g a d) (hg : g ≤ h) : Realized U z h a d := by
  obtain ⟨W,hW,he⟩ := hu
  exact ⟨W,hW.mono hg,he⟩

theorem wire (hu : Realized U z g a d) {r c : B ≃ A} (hr : Wiring r) (hc : Wiring c) :
    Realized (U.submatrix r c) z g a d := by
  obtain ⟨W,hW,he⟩ := hu
  exact ⟨_,hW.wire (work_wiring hr) (work_wiring hc),joint_wire _ _ he⟩

theorem right (hu : Realized U z g a d) (hd : 0 ≤ d)
    (B : Type) [Reg B] [Fintype B] [DecidableEq B] : Realized (onRight B U) z g a d := by
  obtain ⟨W,hW,he⟩ := hu
  exact ⟨_, (hW.right B).wire (Wiring.assoc _ _ _) (Wiring.assoc _ _ _), joint_right B hd he⟩

theorem after (hu : Realized U z g a d) (hv : Routed V h a) :
    Realized (V * U) z (h+g) a d := by
  obtain ⟨W,hW,he⟩ := hu
  refine ⟨_,(hv.left E).mul hW,?_⟩
  have hh : onLeft V E * init A z = init A z * V := by
    ext ⟨i,e⟩ j
    rw [mul_init, init_mul, onLeft_apply]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (init A z), ← hh, Matrix.mul_assoc]
  exact post (hv.iso.onLeft E) he

/-- Move a register restored in the ideal calculation into the work space.
The actual calculation may still have error d on that register. -/
theorem hide {T : Sq (A × B)} {b : B} (ht : Realized T z g a d)
    (h : T * init A b = init A b * U) : Realized U (b,z) g a d := by
  obtain ⟨W,hW,he⟩ := ht
  let e := (Equiv.prodAssoc A B E).symm
  refine ⟨_,hW.wire (Wiring.assoc A B E).symm (Wiring.assoc A B E).symm,?_⟩
  have k := pre (init_iso (A := A) b) he
  rw [Matrix.mul_assoc (init (A × B) z) T, h, ← Matrix.mul_assoc (init (A × B) z)] at k
  convert k.coords e (Equiv.refl A) using 1
  · ext ⟨i,a,r⟩ j
    have select (X : Op (A × B) ((A × B) × E)) (y : (A × B) × E) :
        (X * init A b) y j = X y (j,b) := by
      simp [init, appendKet, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]
    simp [e, select, mul_init]
  · have hh : ((init (A × B) z * init A b) * U).submatrix e (Equiv.refl A) =
        init A (b,z) * U := by
      rw [← submatrix_mul_equiv _ _ e (Equiv.refl A)]
      suffices heq : (init (A × B) z * init A b).submatrix e (Equiv.refl A) =
          init A (b,z) by rw [heq]; rfl
      ext ⟨i,a,r⟩ j
      simp [e, init, appendKet, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]
      split_ifs <;> simp_all
    exact hh.symm

theorem reserve (hu : Realized U z g a d) (hd : 0 ≤ d) (b : B) : Realized U (b,z) g a d := by
  apply hide ((hu.right hd B).wire (Wiring.comm A B) (Wiring.comm A B))
  ext ⟨i,e⟩ j
  simp [mul_init, init_mul, onRight_apply]

theorem work (hu : Realized U z g a d) {f : D ≃ E} (hf : Wiring f) {w : D}
    (hw : f w = z) : Realized U w g a d := by
  obtain ⟨W,hW,he⟩ := hu
  let r := (Equiv.refl A).prodCongr f
  refine ⟨_,hW.wire ((Wiring.refl A).prod hf) ((Wiring.refl A).prod hf),?_⟩
  convert he.coords r (Equiv.refl A) using 1
  · ext ⟨i,a⟩ j
    simp [r, mul_init, hw]
  · ext ⟨i,a⟩ j
    simp [r, init_mul, ← hw]

end Realized

theorem padding (s t : ℕ) (j i : Word s) (k : Word t) :
    qft (s+t) (packOut s t (j,k)) (joinEquiv s t (i,0)) = sc t * qft s j i := by
  rw [exact_step s t, step_apply]
  simp [full, qft_apply]

/-- The extra high bits of the output form the product of t plus states. -/
theorem remove_padding {s t : ℕ} {H : Sq (Word t)} (hi : IsIso H)
    (hh : H *ᵥ basis 0 = plus t) :
    onRight (Word s) Hᴴ * ((qft (s+t)).submatrix (packOut s t) (joinEquiv s t)) *
        init (Word s) (0 : Word t) =
      init (Word s) (0 : Word t) * qft s := by
  have he : Hᴴ *ᵥ plus t = basis 0 := by
    rw [← hh, mulVec_mulVec, hi.gram, one_mulVec]
  ext ⟨j,k⟩ i
  rw [mul_init, init_mul, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [onRight_apply, ite_mul, zero_mul, submatrix_apply, padding,
    ← mul_assoc]
  have hk := congrFun he k
  simp [mulVec, dotProduct, plus, ← Finset.sum_mul] at hk
  simp [← Finset.sum_mul, hk, ite_mul]

/-- Reuse one circuit of width P. We reserve P work bits for padding,
of which P-s are active and s are spectators. -/
theorem padded {P s : ℕ} (hP : Realized (qft P) z g a d) (hd : 0 ≤ d) (hs : s ≤ P) :
    Realized (qft s) ((0 : Word P), z) (P+g) a d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨H,hH,hh⟩ := plus_cost (P := 3) t
  rw [zeros_word] at hh
  have h₁ := hP.wire (Wiring.out s t) (Wiring.join s t)
  have h₂ := Realized.hide (h₁.after (routed ((hH.adjoint.right (Word s)).mono le_rfl (Nat.zero_le a))))
    (remove_padding hH.iso hh)
  have h₃ := h₂.reserve hd (0 : Word s)
  apply (h₃.mono (by omega : t + g ≤ s+t+g)).work
    (((Wiring.join s t).symm.prod (Wiring.refl E)).trans (Wiring.assoc _ _ _))
  have hz : (joinEquiv s t).symm 0 = (0,0) := by
    apply (joinEquiv s t).injective
    rw [Equiv.apply_symm_apply]
    apply ZMod.val_injective
    simp
  simp [hz]

end UnitaryQFT
