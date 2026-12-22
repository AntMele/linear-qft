import UnitaryQFT.BitPairs.Labels

/-! The first half of the groups hold the local intervals. The first group in the second half holds all distant pairs. Extra groups have weight zero and only pad the number of groups to a power of two. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace BitPairs

open Taylor
variable {p q r a b s t i j w n G F H P d m u k N : ℕ}


abbrev Grp (p : ℕ) := Fin (Aligned.groupsOf p)
abbrev Local (p : ℕ) := Fin (intervalsOf p)

def origin (p : ℕ) : Local p := ⟨0,by unfold intervalsOf; positivity⟩
def numbering (p : ℕ) : (Local p ⊕ Local p) ≃ Grp p := finSumFinEquiv

def extend {A : Type} (f : Local p → A) (d zero : A) (i : Grp p) : A :=
  Sum.elim f (fun j => if j = origin p then d else zero) ((numbering p).symm i)

theorem extended (f : Local p → ℂ) (d : ℂ) :
    ∑ i, extend f d 0 i = (∑ i, f i) + d := by
  rw [←(numbering p).sum_comp (extend f d 0),Fintype.sum_sum_type]
  simp [extend]

def input (h : Shift P) (x : Word P) : Streams :=
  (reverseBit (x+h.1),reverseBit x,reverseBit h.1)

def outputBits (h : Shift P) (y : Word P) : Streams :=
  (bit (y-h.2),bit h.2,bit (y-h.2))

def offset (u : ℕ) (X : Streams) : Streams :=
  (fun j => X.1 (u+j),fun j => X.2.1 (u+j),fun j => X.2.2 (u+j))

noncomputable def shortSum (p q : ℕ) (X Y : Streams) (i : Local p) :=
  ∑ z : Label p, ticket q (cut p) true (size p) (2*size p)
    (offset (i.val*size p) X) (offset (i.val*size p) Y) z

noncomputable def longSum (p q : ℕ) (X Y : Streams) :=
  ∑ z : Label p, ticket q (cut p) false (2^p) (2^p) X Y z

noncomputable def family (p q : ℕ) (X Y : Streams) :=
  extend (shortSum p q X Y) (longSum p q X Y) 0

theorem data_fit {c : Compact.Machine} (h : Aligned.Ready c p) : 2*size p ≤ 2^p := by
  rw [size,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) h.localSize

theorem small_eq {c : Compact.Machine} (h : Aligned.Ready c p)
    (a : Shift P) (x y : Word P) (q : ℕ) (i : Local p) :
    shortSum p q (input a x) (outputBits a y) i =
      Complex.I * (shortBlock q (cut p) (size p) (x+a.1) (y-a.2) i.val +
        shortBlock q (cut p) (size p) x a.2 i.val -
        shortBlock q (cut p) (size p) a.1 (y-a.2) i.val) := by
  have hh := data_fit h
  rw [shortSum,labels _ _ _ (by omega) hh]
  rfl

theorem decomposition {c : Compact.Machine} (h : Aligned.Ready c p)
    (hp : q*r = 2^p) (hw : q = Dyadic.wordWidth p)
    (a : Shift (q*r)) (x y : Word (q*r)) :
    ((2*Real.pi:ℝ):ℂ) * ∑ i, family p q (input a x) (outputBits a y) i =
      Taylor.combined (residual q r) a y x := by
  rw [family,extended]
  simp only [small_eq h,←mul_sum,sum_sub_distrib,sum_add_distrib]
  rw [longSum,labels _ _ _ le_rfl le_rfl]
  simp only [input,outputBits,←hp,combined,Matrix.of_apply,Complex.ofReal_mul,
    Complex.ofReal_add,Complex.ofReal_sub]
  rw [←specialized h hp hw (x+a.1) (y-a.2),←specialized h hp hw x a.2,
    ←specialized h hp hw a.1 (y-a.2)]
  ring

end BitPairs

end UnitaryQFT.Preprocessing.Wired
