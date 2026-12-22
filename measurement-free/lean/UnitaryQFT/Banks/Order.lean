import UnitaryQFT.Banks.Mark

/-! The input pairs are read from the most significant end. Read the output from the other end without reversing the bits inside any word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Banks

open Twirl Layer Outer Calibration Words WordLayers
variable {A B : Type} {q p a b n m k r g j : ℕ} {d e : ℝ}


def sideBit (q : ℕ) : Fin q ⊕ Fin q ≃ Fin 2 × Fin q where
  toFun := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  invFun x := if x.1 = 0 then .inl x.2 else .inr x.2
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨i,j⟩;fin_cases i <;> rfl

def rows (k : ℕ) : (Fin (k+1) × Fin 2) ≃ Fin (2*(k+1)) :=
  finProdFinEquiv.trans (finCongr (mul_comm _ _))

def serial (q k : ℕ) : Pos (Pairs q k) ≃ (Fin (2*(k+1)) × Fin q) :=
  ((Equiv.prodCongr (Equiv.refl _) (sideBit q)).trans
    (Equiv.prodAssoc _ _ _).symm).trans (Equiv.prodCongr (rows k) (Equiv.refl _))

def slots (q k : ℕ) (b : Bool) : Pos (Pairs q k) ≃ Pos (Register q k) :=
  (serial q k).trans ((Equiv.prodCongr (if b then Fin.revPerm else Equiv.refl _)
    (Equiv.refl _)).trans (finProdFinEquiv.trans (finCongr (mul_comm _ _))))

theorem bit_at (b : Bool) (x : Register q k) (i : Pos (Pairs q k)) :
    atBit (pack q k b x) i = atBit x (slots q k b i) := by
  have hh (t : ℕ) (j : Fin q) :
      bit (part q x.val t) j.val = x.val.testBit (j.val+q*t) := by
    simp [bit,part_val,wordDigit,←pow_mul,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
  rcases i with ⟨i,j|j⟩
  · have hs : (slots q k b (i,.inl j)).val =
        j.val + q*(if b then 2*(k+1)-1-2*i.val else 2*i.val) := by
      cases b
      · change j.val+q*(0+2*i.val) = j.val+q*(2*i.val)
        rw [zero_add]
      · change j.val+q*(((rows k) (i,0)).rev.val) = j.val+q*(2*(k+1)-1-2*i.val)
        rw [Fin.val_rev,show ((rows k) (i,0)).val = 0+2*i.val from rfl]
        congr 2
        omega
    rw [at_word,bit,hs]
    exact hh _ j
  · have hs : (slots q k b (i,.inr j)).val =
        j.val + q*(if b then 2*(k+1)-1-(2*i.val+1) else 2*i.val+1) := by
      cases b
      · change j.val+q*(1+2*i.val) = j.val+q*(2*i.val+1)
        rw [add_comm 1]
      · change j.val+q*(((rows k) (i,1)).rev.val) = j.val+q*(2*(k+1)-1-(2*i.val+1))
        rw [Fin.val_rev,show ((rows k) (i,1)).val = 1+2*i.val from rfl]
        congr 2
        omega
    rw [at_word,bit,hs]
    exact hh _ j

def mapping (q k : ℕ) (a b : Bool) : Read (Register q k) (Register q k) :=
  fun i => Sum.inr (slots q k a ((slots q k b).symm i))

noncomputable def ordering (q k : ℕ) (a b : Bool) : Equiv.Perm (Register q k) :=
  (pack q k a).trans (pack q k b).symm

theorem mapping_ok (q k : ℕ) (a b : Bool) :
    Reads (mapping q k a b) (ordering q k a b) := by
  intro x i
  obtain ⟨j,rfl⟩ := (slots q k b).surjective i
  change atBit ((pack q k b).symm (pack q k a x)) _ =
    atBit x (slots q k a ((slots q k b).symm _))
  rw [←bit_at,Equiv.apply_symm_apply,Equiv.symm_apply_apply,bit_at]

def permute (q k : ℕ) := Words.shuffle (wordOrder (q*(2*(k+1))))
  (mapping q k true false) (mapping q k false true)

theorem permute_ok (q k : ℕ) : Has (permute q k) (perm (ordering q k true false)) :=
  Words.shuffle_ok _ (mapping_ok _ _ true false) (mapping_ok _ _ false true)
    (ordering q k true false).left_inv

end Banks

end UnitaryQFT.Preprocessing.Wired
