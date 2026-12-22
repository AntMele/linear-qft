import UnitaryQFT.BitPlans.Validate
import UnitaryQFT.BitPlans.Raw

/-! Read the first field, compute its occupied rows and count them in a binary register. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open Encoding Batch
set_option synthInstance.maxSize 8192

namespace BitPlans

variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [Fintype I] [DecidableEq I]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {a b d n m k s : ℕ} {f : A → B} {g : A → D} {h : B → D}

namespace Code

open Encoding.Sparse
variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {t : ℕ}


def firstField (e : Cell J R K ↪ Fin n × Fin k) (j : Index J) :
    Code (fun x : Panel n k => fun y => columns e x (.inl y)) (6*j.count) :=
  read (r:=fun i => .inr ((e (.inl i.1)).1,(e (.inl i.1)).2,()))
    (fun _ _ => rfl) (flags j)

variable {rows : Finset J → Finset R}

@[inline] def seedRows (e : Cell J R K ↪ Fin n × Fin k) (j : Index J) (a m : ℕ)
    (c : Code (rowIndicators rows) b) :
    Code (rowList (m:=m) (a:=a) e rows) (4500*n*(k+1)+7*j.count+b) := by
  let z := ((seedGroups a n k m).thenDo (panelOrder n k) (firstField e j)).thenDo (flags j) c
  refine (z.same (v:=rowList e rows) ?_).weaken ?_
  · intro x
    unfold rowIndicators rowList
    congr 2
    ext i
    simp [readTerm,recover,rawKey]
  · ring_nf; omega

@[inline] def seedHeight (e : Cell J R K ↪ Fin n × Fin k) (r : Index R)
    (c : Code (rowList (m:=m) (a:=a) e rows) b) :
    Code (rawCount (m:=m) (a:=a) (keyCount e rows))
      (b + (r.count+1)*(140*countWidth m+2)) := by
  refine ((c.thenDo (flags r) (count r (countWidth m))).same
    (v:=rawCount (keyCount e rows)) ?_).weaken ?_
  · intro u
    simp [rawCount,keyCount,rowList,bitSet,wt]
  · ring_nf; omega

theorem onKeys (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ)
    (rows : Finset J → Finset R) (u : Raw a n k m) :
    validate s t e (u.2.1, readGroups u.2.2.1, rowList e rows u) =
      rawValid (keySet a s t e rows) u := by
  apply Bool.eq_iff_iff.mpr
  rw [rawValid,decide_eq_true_eq]
  have hi : indexWord (rawKey u).1 = u.2.1 := ZMod.natCast_zmod_val _
  have he := validate_iff s t e rows (rawKey u)
  rw [hi] at he
  exact he

@[inline] def seedOk (j : Index J) (r : Index R) (q : Index K) (s t : ℕ)
    (hn : (cellIndex j r q).count ≤ n*k)
    (c : Code (rowList (a:=a) (m:=m) (layoutOf (cellIndex j r q) hn) rows) b) :
    Code (rawValid (a:=a) (m:=m) (keySet a s t (layoutOf (cellIndex j r q) hn) rows))
      (b + 250000*(a+1) + 250000*(n*k+n+1)*(countWidth (n*k)+1)) := by
  let z := (seedIndex a n k m).both ((seedGroups a n k m).both c)
  let v := verify j r q s t a _ hn (width_count (n*k)).2.1
  refine ((z.thenDo (checkOrder a n k r) v).same
    (v:=rawValid (keySet a s t (layoutOf (cellIndex j r q) hn) rows))
    (onKeys _ _ _ _)).weaken ?_
  have he := cellSize j r q
  rw [he] at hn
  have hh := Nat.mul_le_mul_right (countWidth (n*k)) hn
  unfold fieldBound
  ring_nf at hh ⊢
  omega

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
