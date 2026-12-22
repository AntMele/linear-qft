import HexagonV2.Depth.Inputs

/-!
# Ordinary and controlled inputs

Both targets contain an n-qubit Fourier transform on a fixed subspace.
For the controlled transform we fix the control bit to one.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n a w : ℕ} {V : Sq A}

structure Target (n : ℕ) (V : Sq A) where
  iso : IsIso V
  encode : Word n ↪ A
  data : Fin n ↪ Pos A
  bitEq : ∀ x i, atBit (encode x) (data i) = atBit x i
  action : V * move encode = move encode * qft n

namespace Target

def plain (n : ℕ) : Target n (qft n) where
  iso := qft_iso n
  encode := Function.Embedding.refl _
  data := Function.Embedding.refl _
  bitEq _ _ := rfl
  action := by
    ext x y
    rw [move_col,Matrix.mul_apply]
    simp [move]

def controlled (n : ℕ) : Target n (ctrl (qft n)) where
  iso := ctrl_iso (qft_iso n)
  encode := ⟨fun x => (true,x),fun _ _ h => (Prod.mk.inj h).2⟩
  data := Function.Embedding.inr
  bitEq _ _ := rfl
  action := by
    ext ⟨b,x⟩ y
    rw [move_col,Matrix.mul_apply]
    cases b <;> simp [move,ctrl,branches]

variable (T : Target n V) (e : Pos A ≃ Fin w)

def wire (a : ℕ) : Fin n ↪ Fin (w+a) := T.data.trans ⟨(initial e a).data,(initial e a).one⟩

theorem embed : IsIso (move T.encode) := by
  apply isIso_gram
  ext i j
  rw [move_col,conjTranspose_apply,Matrix.one_apply]
  by_cases h : i = j
  · simp [move,h]
  · simp [move,h,Ne.symm h]

def start (x : Word n) := move T.encode *ᵥ Inputs.input x

theorem norm_start (x : Word n) : len (T.start x) = 1 :=
  (T.embed _).trans (Inputs.unit _)

theorem ideal (x : Word n) : V *ᵥ T.start x = basis (T.encode (-x)) := by
  rw [start,mulVec_mulVec,T.action,← mulVec_mulVec,Inputs.ideal]
  funext y
  rw [mul_basis]
  simp [move,basis,Pi.single_apply]

def readWord (a : ℕ) (y : Fin (w+a) → Bool) : Word n :=
  (bitsEquiv n).symm fun i => y (T.wire e a i)

theorem read_config (x : Word n) :
    T.readWord e a (config e a (T.encode x)) = x := by
  apply (bitsEquiv n).injective
  rw [readWord,Equiv.apply_symm_apply]
  funext i
  exact ((initial_holds e a).read _ (T.data i)).trans (T.bitEq x i)

def shift (a b : ℕ) : Sq (Fin (w+a) → Bool) :=
  diagonal (fun y => Inputs.phase b (T.readWord e a y))

theorem shift_iso (a b : ℕ) : IsIso (T.shift e a b) := diagonal_iso fun _ => norm_χ _

theorem shift_local (hn : 6 ≤ n) (a b : ℕ) :
    Supported ((Inputs.window hn b).image (T.wire e a)) (T.shift e a b) := by
  refine diagonal_support ?_
  intro m hm y
  apply Inputs.depends hn b
  intro i hi
  change bitsEquiv n (T.readWord e a _) i = bitsEquiv n (T.readWord e a _) i
  simp only [readWord,Equiv.apply_symm_apply,Precision.mix_apply,
    hm _ (mem_image_of_mem _ hi),Bool.false_xor]

theorem shift_move (b : ℕ) :
    T.shift e a b * (loadWith e a * move T.encode) =
      (loadWith e a * move T.encode) * diagonal (Inputs.phase b) := by
  rw [loadWith,move_mul]
  ext i j
  rw [shift,diagonal_mul,mul_diagonal]
  by_cases h : i = config e a (T.encode j)
  · subst i; rw [T.read_config,mul_comm]
  · simp [move,h]

theorem shift_close (hn : 6 ≤ n) (a b : ℕ) :
    len (loadWith e a *ᵥ T.start (2^b) -
      T.shift e a b *ᵥ loadWith e a *ᵥ T.start 0) ≤ 1/8 := by
  rw [start,start,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc,T.shift_move,
    ← mulVec_mulVec _ _ (diagonal (Inputs.phase b)),← mulVec_sub,(loadWith_iso e a).mul T.embed]
  exact Inputs.close hn b

end Target
end HexagonV2
