import LinearQFT.Circuit.Reversible

/-! Composition rules for phase circuits, including parity phases. -/

noncomputable section
namespace LinearQFT.Circuit
open Matrix Finset

variable {A B I : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
variable {P g a k b d : ℕ}

def Phase (P : ℕ) (f : A → ℂ) (g a : ℕ) := Gates P (diagonal f) g a

namespace Phase
variable {f r : A → ℂ}

theorem gate (h : Phase P f g a) : Gates P (diagonal f) g a := h

theorem mono (h : Phase P f g a) (hg : g ≤ k) (ha : a ≤ b) : Phase P f k b :=
  h.gate.mono hg ha

theorem change (h : Phase P f g a) (hr : ∀ x, f x = r x) : Phase P r g a :=
  (funext hr : f = r) ▸ h

theorem mul (h : Phase P f g a) (hr : Phase P r k b) :
    Phase P (fun z => f z * r z) (g+k) (max a b) :=
  (h.gate.mul hr.gate).congr (diagonal_mul_diagonal _ _)

theorem one : Phase P (fun _ : A => 1) 0 0 := by
  apply Gates.skip.congr
  simp

theorem prod (s : Finset I) (f : I → A → ℂ) (h : ∀ i ∈ s, Phase P (f i) g a) :
    Phase P (fun z => ∏ i ∈ s, f i z) (s.card * g) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty, card_empty, zero_mul]
    exact one.mono le_rfl (Nat.zero_le _)
  | @insert i s hi ih =>
    have hi' := h i (mem_insert_self _ _)
    have ht := ih (fun j hj => h j (mem_insert_of_mem hj))
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, add_comm _ g]
    exact (hi'.mul ht).mono le_rfl (max_self _).le

theorem view (h : Phase P f g a) {e : B ≃ A} (he : Wiring e) :
    Phase P (fun x => f (e x)) g a := by
  apply (h.gate.view he).congr
  ext i j
  simp [diagonal_apply]

theorem left (h : Phase P f g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Phase P (fun z : A × B => f z.1) g a := by
  apply (h.gate.left B).congr
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases hh : x = y <;> simp [onLeft_apply, diagonal_apply, hh]

theorem right (h : Phase P f g a) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Phase P (fun z : B × A => f z.2) g a :=
  (h.left B).view (Wiring.comm _ _)

theorem through (h : Phase P f g a) {e : A → A} (he : Reversible P e k b) :
    Phase P (fun z => f (e z)) (k+(g+k)) (max b (max a b)) := by
  apply (he.gate.adjoint.mul (h.gate.mul he.gate)).congr
  have E : diagonal f * move e = move e * diagonal (fun z => f (e z)) := by
    ext i j
    rw [diagonal_mul, mul_diagonal]
    by_cases hij : i = e j
    · subst i; simp [move]
    · simp [move,hij]
  rw [E, ← Matrix.mul_assoc, he.gate.iso.gram, Matrix.one_mul]

theorem single (t : Word d) (hd : d ≤ P) :
    Phase P (fun x : Bool => if x then χ t else 1) 1 0 :=
  Gates.phase t hd

theorem wire (i : Pos A) (t : Word d) (hd : d ≤ P) :
    Phase P (fun z : A => if atBit z i then χ t else 1) 1 0 :=
  ((single t hd).left _).view (Wiring.single i)

theorem pairParity (t : Word d) (hd : d ≤ P) :
    Phase P (fun z : Bool × Bool => if z.2 ^^ z.1 then χ t else 1) 3 0 :=
  ((single t hd).right Bool).through Reversible.cnot

end Phase
end LinearQFT.Circuit
