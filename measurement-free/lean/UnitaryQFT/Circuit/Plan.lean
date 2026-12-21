import UnitaryQFT.Quantum.Composition
import LinearQFT.Blocks.Width
import LinearQFT.Circuit.Layout

/-! A circuit at the granularity of short QFT calls. Wiring may only regroup
and permute registers. In particular, an arbitrary basis permutation is not
a free operation. The same work register is used at every leaf. -/

noncomputable section
namespace UnitaryQFT
open Matrix LinearQFT LinearQFT.Blocks

open LinearQFT.Circuit

variable {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

def withWork (E : Type) (e : A ≃ B) : (A × E) ≃ (B × E) :=
  e.prodCongr (Equiv.refl E)

/-- Pair the ideal transform with its actual implementation.
The leaf family f is fixed before the choice of a circuit. -/
inductive Plan (P : ℕ) (f : ∀ s : ℕ, Sq (Word s × E)) :
    {A : Type} → [Reg A] → [Fintype A] → [DecidableEq A] → Sq A → Sq (A × E) → ℕ → Prop
  | call (s : ℕ) (hs : s ≤ P) : Plan P f (qft s) (f s) 1
  | backward (s : ℕ) (hs : s ≤ P) : Plan P f (qft s)ᴴ (f s)ᴴ 1
  | seq {A : Type} [Reg A] [Fintype A] [DecidableEq A] {U V : Sq A} {W T : Sq (A × E)}
      {i j : ℕ} : Plan P f U W i → Plan P f V T j → Plan P f (V * U) (T * W) (i+j)
  | right (B : Type) [Reg B] [Fintype B] [DecidableEq B] {A : Type} [Reg A] [Fintype A] [DecidableEq A]
      {U : Sq A} {W : Sq (A × E)} {k : ℕ} : Plan P f U W k →
        Plan P f (onRight B U) ((onRight B W).submatrix
          (Equiv.prodAssoc B A E) (Equiv.prodAssoc B A E)) k
  | wire {A B : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
      {U : Sq A} {W : Sq (A × E)} {k : ℕ} {r c : B ≃ A} :
      Wiring r → Wiring c → Plan P f U W k →
      Plan P f (U.submatrix r c) (W.submatrix (withWork E r) (withWork E c)) k

omit [Fintype E] in
theorem init_mul (z : E) (U : Sq A) (a b : A) (e : E) :
    (init A z * U) (a,e) b = if e = z then U a b else 0 := by
  simp [init, appendKet, Matrix.mul_apply, ite_mul]

theorem mul_init (z : E) (W : Sq (A × E)) (a b : A) (e : E) :
    (W * init A z) (a,e) b = W (a,e) (b,z) := by
  simp [init, appendKet, Matrix.mul_apply, Fintype.sum_prod_type, mul_ite]

theorem joint_wire {z : E} {d : ℝ} {U : Sq A} {W : Sq (A × E)}
    (r c : B ≃ A) (h : Near (W * init A z) (init A z * U) d) :
    Near (W.submatrix (withWork E r) (withWork E c) * init B z)
      (init B z * U.submatrix r c) d := by
  convert h.coords (withWork E r) c using 1
  · ext ⟨i,e⟩ j
    simp [withWork, mul_init]
  · ext ⟨i,e⟩ j
    simp [withWork, init_mul]

theorem joint_right (B : Type) [Fintype B] [DecidableEq B]
    {z : E} {d : ℝ} (hd : 0 ≤ d) {U : Sq A} {W : Sq (A × E)}
    (h : Near (W * init A z) (init A z * U) d) :
    Near ((onRight B W).submatrix (Equiv.prodAssoc B A E) (Equiv.prodAssoc B A E) *
      init (B × A) z) (init (B × A) z * onRight B U) d := by
  convert (h.onRight hd B).coords (Equiv.prodAssoc B A E) (Equiv.refl (B × A)) using 1
  · ext ⟨⟨b,i⟩,e⟩ ⟨c,j⟩
    simp [mul_init, onRight_apply]
  · ext ⟨⟨b,i⟩,e⟩ ⟨c,j⟩
    simp [init_mul, onRight_apply]
    split_ifs <;> rfl

variable [Reg A] {P k : ℕ} {f : ∀ s : ℕ, Sq (Word s × E)} {U : Sq A} {W : Sq (A × E)}

omit [DecidableEq E] in
theorem Plan.left (B : Type) [Reg B] [Fintype B] [DecidableEq B] (h : Plan P f U W k) :
    ∃ T : Sq ((A × B) × E), Plan P f (onLeft U B) T k := by
  have g := Plan.wire (.comm A B) (.comm A B) (h.right B)
  have he : (onRight B U).submatrix (Equiv.prodComm A B) (Equiv.prodComm A B) =
      onLeft U B := by ext ⟨i,b⟩ ⟨j,c⟩; simp [onRight_apply, onLeft_apply]
  rw [he] at g
  exact ⟨_, g⟩

/-- Each leaf may leak amplitude into the work register. The accumulated
joint error is still at most the sum of the individual errors. -/
theorem Plan.sound {z : E} {d : ℝ} (hd : 0 ≤ d) (h : Plan P f U W k)
    (leaf : ∀ s, s ≤ P → IsIso (f s) ∧
      Near (f s * init (Word s) z) (init (Word s) z * qft s) d) :
    IsIso U ∧ IsIso W ∧ Near (W * init A z) (init A z * U) (k * d) := by
  induction h with
  | call s hs => simpa using And.intro (qft_iso s) (leaf s hs)
  | backward s hs =>
    obtain ⟨hu, he⟩ := leaf s hs
    exact ⟨adj_iso (qft_iso s), adj_iso hu, by simpa using joint_inverse hu (qft_iso s) he⟩
  | seq _ _ h₁ h₂ =>
    exact ⟨h₂.1.mul h₁.1, h₂.2.1.mul h₁.2.1, by
      simpa only [Nat.cast_add, add_mul] using joint_step h₂.2.1 h₁.1 h₁.2.2 h₂.2.2⟩
  | right B _ ih =>
    exact ⟨ih.1.onRight B, (ih.2.1.onRight B).coords _ _,
      joint_right B (by positivity) ih.2.2⟩
  | wire _ _ _ ih =>
    exact ⟨ih.1.coords _ _, ih.2.1.coords _ _, joint_wire _ _ ih.2.2⟩

end UnitaryQFT
