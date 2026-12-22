import UnitaryQFT.BitPlans.Fields
import UnitaryQFT.BitPlans.Packing

/-! An address past the last field must contain zero. The remaining tests operate on the original positions. -/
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


def cellIndex (j : Index J) (r : Index R) (q : Index K) : Index (Cell J R K) :=
  j.sum (r.sum (q.sum q))

omit [Fintype J] [Fintype R] [Fintype K] [DecidableEq J] [DecidableEq R] [DecidableEq K] in
theorem cellSize (j : Index J) (r : Index R) (q : Index K) :
    (cellIndex j r q).count = j.count + (r.count + (q.count + q.count)) := rfl

def checkOrder (a n k : ℕ) (r : Index R) :
    Pos (CheckData n k a R) ≃ Fin (a+(n*k+r.count)) :=
  joinOrder (wordOrder a) (joinOrder (panelOrder n k) (flags r))

def bitsRead (e : Cell J R K ↪ Fin n × Fin k) (u : I → Cell J R K) :
    Read (CheckData n k a R) (I → Bool) :=
  fun i => .inr (Sum.inr (Sum.inl ((e (u i.1)).1,(e (u i.1)).2,())))

omit [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K] in
theorem bits_use (e : Cell J R K ↪ Fin n × Fin k) (u : I → Cell J R K) :
    Reads (bitsRead (a:=a) e u) (fun x i => columns e x.2.1 (u i)) := fun _ _ => rfl

def verify (j : Index J) (r : Index R) (q : Index K) (s t a d : ℕ)
    (hn : (cellIndex j r q).count ≤ n*k) (hd : n*k < 2 ^ d) :
    Code (validate (a:=a) s t (layoutOf (cellIndex j r q) hn))
      (fieldBound a d j.count r.count q.count + 35000*(n*k+1)) := by
  let e := layoutOf (cellIndex j r q) hn
  have hc := cellSize j r q
  have hw : Reads (A:=CheckData n k a R) (B:=Word a) (fun u => .inr (Sum.inl u)) Prod.fst := fun _ _ => rfl
  have ho : Reads (A:=CheckData n k a R) (B:=R → Bool) (fun u => .inr (Sum.inr (Sum.inr u))) (fun x => x.2.2) := fun _ _ => rfl
  have hp : Reads (A:=CheckData n k a R) (B:=Panel n k) (fun u => .inr (Sum.inr (Sum.inl u))) (fun x => x.2.1) := fun _ _ => rfl
  let c := fields j r q s t d hw
    (bits_use e Sum.inl) (bits_use e (fun x => .inr (Sum.inl x)))
    ho
    (bits_use e (fun x => .inr (Sum.inr (Sum.inl x))))
    (bits_use e (fun x => .inr (Sum.inr (Sum.inr x)))) (by omega) (by omega) (by omega)
  let p := (padding (cellIndex j r q) hn).pre
    hp (panelOrder n k)
  exact (p.meet c).weaken (by omega)

end Code

end BitPlans

end UnitaryQFT.Preprocessing.Wired
