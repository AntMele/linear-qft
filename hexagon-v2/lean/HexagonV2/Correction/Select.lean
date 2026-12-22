import HexagonV2.Correction.Offsets

/-!
# A single call with all input and output tests

A different flag records each failed projection. Consequently neither
a failed input test nor a failed frequency test can be undone by the
other projection.
-/

noncomputable section
namespace HexagonV2.Correction
open HexagonV2.Overlap LinearQFT UnitaryQFT UnitaryQFT.Taylor Finset Matrix
open scoped Real ComplexConjugate Matrix.Norms.L2Operator

variable {q r g : ℕ}

variable {X B D : Type} [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D]

def mark (f : X → Flags) : Equiv.Perm (X × Flags) where
  toFun := fun x => (x.1, x.2.1 ^^ (f x.1).1, x.2.2 ^^ (f x.1).2)
  invFun := fun x => (x.1, x.2.1 ^^ (f x.1).1, x.2.2 ^^ (f x.1).2)
  left_inv := fun _ => by simp
  right_inv := fun _ => by simp

def restricted (U : Sq X) (p h : X → Bool) : Sq (X × Flags) :=
  perm (mark (fun x => (false,!(h x)))) * (onLeft U Flags *
    perm (mark (fun x => (!(p x),false))))

theorem restricted_iso {U : Sq X} (hu : IsIso U) (p h : X → Bool) :
    IsIso (restricted U p h) :=
  (perm_iso _).mul ((hu.onLeft _).mul (perm_iso _))

theorem restricted_block (U : Sq X) (p h : X → Bool) :
    zeroBlock (init X (false,false)) (restricted U p h) =
      diagonal (fun y => if h y then 1 else 0) * U * diagonal (fun x => if p x then 1 else 0) := by
  ext y x
  have he (f : Equiv.Perm (X × Flags)) (z w : X × Flags) :
      (onLeft U Flags * perm f) z w = onLeft U Flags z (f w) := by
    simp [Matrix.mul_apply,perm]
  rw [init_entry,restricted,perm_mul,he,Matrix.mul_diagonal,diagonal_mul]
  change onLeft U Flags (y,false ^^ false,false ^^ (!(h y)))
    (x,false ^^ (!(p x)),false ^^ false) = _
  rw [onLeft_apply]
  cases p x <;> cases h y <;> simp

def markOffsets (q r g : ℕ) :=
  restricted (circuit (2^q) g) (fun a => decide (allowed (2^r) a.2))
    (fun b => decide (valid (2^r) b.2))

theorem markOffsets_zero (q r g : ℕ) :
    zeroBlock (init (Data q g) (false,false)) (markOffsets q r g) = base q r g := by
  rw [markOffsets,restricted_block]
  simp [base,filterOut,cutoff]

theorem commute_append (U : Sq X) (v : Ket B) :
    onLeft U B * appendKet X v = appendKet X v * U := by
  ext ⟨y,b⟩ x
  simp [Matrix.mul_apply,Fintype.sum_prod_type,onLeft_apply,appendKet,
    mul_ite,ite_mul,mul_comm]

def liftData (U : Sq X) (B D : Type) [DecidableEq B] [DecidableEq D] (d : ℕ) :=
  onLeft (onLeft (onLeft U B) Flags) (Option (Taylor.Sequence D d))

omit [DecidableEq X] in
theorem liftData_iso {U : Sq X} (hu : IsIso U) (d : ℕ) :
    IsIso (liftData U B D d) := ((hu.onLeft _).onLeft _).onLeft _

theorem commute_embedding (T : BitTests X D) (U : Sq X) (d : ℕ) (z : B) :
    liftData U B D d * T.embedding d z = T.embedding d z * U := by
  simp only [liftData,BitTests.embedding,appendWork,flagInit,init]
  rw [← Matrix.mul_assoc,commute_append,Matrix.mul_assoc,← Matrix.mul_assoc (onLeft _ _),
    commute_append,Matrix.mul_assoc,commute_append]
  simp only [Matrix.mul_assoc]

end HexagonV2.Correction
