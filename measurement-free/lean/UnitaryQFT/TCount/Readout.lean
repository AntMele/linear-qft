import UnitaryQFT.TCount.Registers
import UnitaryQFT.Quantum.Composition

/-! Initializing, restoring and discarding arbitrary work registers. -/
noncomputable section
namespace UnitaryQFT.TCount
open Matrix Finset LinearQFT
open scoped ComplexConjugate

open LinearQFT.Circuit

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Reg A] [Reg B] {k : ℕ}

theorem reg_basis (x : B) : (regs B).Stable (basis x) := by
  intro j
  have he : ev ((regs B).op j) (basis x) = (regs B).op j x x := by
    rw [ev]; simp [basis,dotProduct,Pi.single_apply]
  have h : ∀ s : Finset (Pos B),
      (∏ i ∈ s, sigma (j i) (atBit x i) (atBit x i)) = 0 ∨
      (∏ i ∈ s, sigma (j i) (atBit x i) (atBit x i)) = 1 ∨
      (∏ i ∈ s, sigma (j i) (atBit x i) (atBit x i)) = -1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [prod_insert ha]
      have ht (i : Axis) (b : Bool) :
          sigma i b b = 0 ∨ sigma i b b = 1 ∨ sigma i b b = -1 := by
        rcases i with ⟨i,u⟩; cases i <;> cases u <;> cases b <;> simp [sigma]
      rcases ht (j a) (atBit x a) with e|e|e <;> rcases ih with g|g|g <;> simp [e,g]
  rw [Frame.r,he,len_basis,reg_entry]
  rcases h univ with e|e|e <;> simp [e]

theorem prepare_reg (A : Type) [Reg A] [Fintype A] [DecidableEq A] (z : B) :
    Run (regs A) (regs (A × B)) 0 (init A z) :=
  (Run.clifford (append_clifford (regs A) (reg_basis z) (len_basis z))).rename
    (fun j => ⟨j,rfl⟩) (unpair_regs A B)

theorem read_one (A : Type) [Reg A] [Fintype A] [DecidableEq A] (b : Bool) :
    Run (regs (A × Bool)) (regs A) 0 (takeBit A b) := by
  apply (read_bit (regs A) b).rename _ (fun j => ⟨j,rfl⟩)
  rintro ⟨j,i⟩
  refine ⟨Sum.elim j (fun _ => i),?_⟩
  rw [← pair_regs (j,(fun _ : Pos Bool => i))]
  change Matrix.kronecker _ (bitFrame.op i) =
    Matrix.kronecker _ ((regs Bool).op (fun _ => i))
  rw [reg_bit]

def post (A : Type) [DecidableEq A] (b : B) : Op (A × B) A :=
  Matrix.of fun x z => if (x,b) = z then 1 else 0

omit [Reg A] [Reg B] in
@[simp] theorem post_mul (z : B) {D : Type} (M : Op D (A × B)) (x : A) (y : D) :
    (post A z * M) x y = M (x,z) y := by
  simp [post,Matrix.mul_apply]

theorem read_many (A : Type) [Reg A] [Fintype A] [DecidableEq A] (z : B) :
    Run (regs (A × B)) (regs A) 0 (post A z) := by
  generalize he : width B = m
  induction m generalizing B with
  | zero =>
    have h : IsEmpty (Pos B) := Fintype.card_eq_zero_iff.mp he
    have hu (z' : B) : z = z' := bit_ext (fun i => (h.false i).elim)
    let e : A × B ≃ A := ⟨Prod.fst, fun x => (x,z),
      fun x => Prod.ext rfl (hu x.2),fun _ => rfl⟩
    have hw : Wiring e := fun j => ⟨Sum.inl j,fun _ => rfl⟩
    have hf : post A z = perm e := by
      ext x ⟨y,u⟩
      simp [post,perm,e,hu u]
    rw [hf]; exact wiring hw
  | succ m ih =>
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Pos B) by
      change 0 < width B; omega)
    let R := {j : Pos B // j ≠ i} → Bool
    let d : B ≃ R × Bool := (singleOut i).trans (Equiv.prodComm _ _)
    have hd : Wiring d := (Wiring.single i).trans (Wiring.comm _ _)
    have hr : width R = m := by
      have hh := eq_width d
      rw [width_prod,width_bool] at hh
      omega
    let e : A × B ≃ (A × R) × Bool :=
      (Equiv.prodCongr (Equiv.refl A) d).trans (Equiv.prodAssoc _ _ _).symm
    have hw : Wiring e := ((Wiring.refl A).prod hd).trans (Wiring.assoc _ _ _).symm
    have hh := ((wiring hw).seq (read_one (A × R) (d z).2)).seq (ih (d z).1 hr)
    have heq : post A (d z).1 * (takeBit (A × R) (d z).2 * perm e) = post A z := by
      ext x y
      rw [post_mul,Matrix.mul_apply]
      simp only [takeBit,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',
        mem_univ,if_true,perm]
      change (if e (x,z) = e y then _ else _) = _
      simp only [e.injective.eq_iff,post,Matrix.of_apply]
    rw [heq] at hh; exact hh

theorem clean {U : Sq A} {V : Sq (A × B)} (h : Run (regs _) (regs _) k V)
    (he : V * zeroIn A B = zeroIn A B * U) :
    Run (regs A) (regs A) k U := by
  have hh := ((prepare_reg A (zeros B)).seq h).seq (read_many A (zeros B))
  have hpost : post A (zeros B) * zeroIn A B = 1 := by
    ext x y; simp [zeroIn,LinearQFT.appendKet,basis,Pi.single_apply,one_apply]
  change Run _ _ (0+k+0) (post A _ * (V * zeroIn A B)) at hh
  rwa [he,← Matrix.mul_assoc,hpost,Matrix.one_mul,zero_add,add_zero] at hh
