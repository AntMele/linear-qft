import LinearQFT.Factory.Edges
import LinearQFT.Quantum.Gram

/-!
Figure 5(b), on a specified pair in an arbitrary array of registers.
One addition is into the first half of the check. The subtraction is
from the second half of the data copy. The back action of a nonideal
check is included in the label update.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Decoder.Graph Matrix Finset

abbrev Wires (p m : ℕ) := Fin m → Pair p
abbrev Joint (p m h : ℕ) := Wires p m × Wires p h

variable {m h p : ℕ}

def productState (x : Batch p m) : Ket (Wires p m) := bundle (fun i => labeled (x i))
def clean (p m : ℕ) := productState (0 : Batch p m)

@[simp] theorem product_norm (x : Batch p m) : len (productState x) = 1 := by
  simp [productState, bundle_len, label_norm]

@[simp] theorem clean_norm (p m : ℕ) : len (clean p m) = 1 := product_norm _

def addFirst (p : ℕ) (e : Edge m h) : Joint p m h ≃ Joint p m h where
  toFun z := (z.1, Function.update z.2 e.2 ((z.2 e.2).1 + (z.1 e.1).1, (z.2 e.2).2))
  invFun z := (z.1, Function.update z.2 e.2 ((z.2 e.2).1 - (z.1 e.1).1, (z.2 e.2).2))
  left_inv z := by simp
  right_inv z := by simp

def subSecond (p : ℕ) (e : Edge m h) : Joint p m h ≃ Joint p m h where
  toFun z := (Function.update z.1 e.1 ((z.1 e.1).1, (z.1 e.1).2 - (z.2 e.2).2), z.2)
  invFun z := (Function.update z.1 e.1 ((z.1 e.1).1, (z.1 e.1).2 + (z.2 e.2).2), z.2)
  left_inv z := by simp
  right_inv z := by simp

def interact (p : ℕ) (e : Edge m h) : Sq (Joint p m h) :=
  perm (subSecond p e) * perm (addFirst p e)

theorem interact_iso (p : ℕ) (e : Edge m h) : IsIso (interact p e) :=
  (perm_iso _).mul (perm_iso _)

theorem pair_identity (u v a c r s x y : Word p) :
    labeled (u,v) (r,s+y) * labeled (a,c) (x-r,y) =
      labeled (u,v-c) (r,s) * labeled (a+u,c) (x,y) := by
  simp only [labeled]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (invM p) _ (invM p), ← χ_add, ← χ_add]
  congr 2
  ring

theorem update_input (x : Batch p m) (z : Wires p m) (i : Fin m) (v : Pair p) :
    productState x (Function.update z i v) =
      labeled (x i) v * ∏ j ∈ univ.erase i, labeled (x j) (z j) := by
  simp only [productState, bundle]
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem update_label (x : Batch p m) (z : Wires p m) (i : Fin m) (l : Label p) :
    productState (Function.update x i l) z =
      labeled l (z i) * ∏ j ∈ univ.erase i, labeled (x j) (z j) := by
  simp only [productState, bundle]
  rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem interact_labels (e : Edge m h) (x : Batch p m) (c : Batch p h) :
    interact p e *ᵥ pairKet (productState x) (productState c) =
      pairKet
        (productState (Function.update x e.1 ((x e.1).1, (x e.1).2 - (c e.2).2)))
        (productState (Function.update c e.2 ((c e.2).1 + (x e.1).1, (c e.2).2))) := by
  funext ⟨z,t⟩
  rw [interact, ← mulVec_mulVec, perm_apply, perm_apply]
  change productState x (Function.update z e.1 ((z e.1).1, (z e.1).2 + (t e.2).2)) *
    productState c (Function.update t e.2
      ((t e.2).1 - (Function.update z e.1 ((z e.1).1, (z e.1).2 + (t e.2).2) e.1).1,
      (t e.2).2)) = _
  simp only [pairKet, Function.update_self, update_input, update_label]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (labeled _ (z e.1)) _ (labeled _ (t e.2))]
  congr 1
  exact pair_identity _ _ _ _ _ _ _ _

def phaseLabels (a : Fin h → Word p) : Batch p h := fun j => (a j, 0)
def us (x : Batch p m) (i : Fin m) := (x i).1
def vs (x : Batch p m) (i : Fin m) := (x i).2

theorem interact_clean (e : Edge m h) (x : Batch p m) (a : Fin h → Word p) :
    interact p e *ᵥ pairKet (productState x) (productState (phaseLabels a)) =
      pairKet (productState x)
        (productState (phaseLabels (Function.update a e.2 (a e.2 + us x e.1)))) := by
  rw [interact_labels]
  have h1 : Function.update x e.1 ((x e.1).1, (x e.1).2 - (phaseLabels a e.2).2) = x := by
    simp [phaseLabels]
  have h2 : Function.update (phaseLabels a) e.2
      ((phaseLabels a e.2).1 + (x e.1).1, (phaseLabels a e.2).2) =
      phaseLabels (Function.update a e.2 (a e.2 + us x e.1)) := by
    funext j
    by_cases hj : j = e.2 <;> simp [Function.update_apply, hj, phaseLabels, us]
  rw [h1,h2]

end LinearQFT.Factory
