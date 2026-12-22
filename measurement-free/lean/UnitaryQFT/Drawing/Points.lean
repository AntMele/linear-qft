import UnitaryQFT.Drawing.Dyadic

/-! For a fixed degree, test the rectangle and the strict order of the samples. The average of the resulting bit is the binomial mass. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Drawing

open BitPlans BitPlans.Code Strips Gather Replicate Digits Sampling
variable {A B D I : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  {m n b a d i k p w g s t j h : ℕ}


abbrev Source (s t j : ℕ) := Grid s t × (Fin j → Grid s t)

def gridCodec (s t : ℕ) : Codec (Grid s t) (s+t) :=
  (Codec.plain s).prod (Codec.plain t)

def inside (x z : Grid s t) :=
  decide (z.1.val < x.1.val) && decide (z.2.val < x.2.val)

def check (x : Source s t j) :=
  (decide (∀ i, inside x.1 (x.2 i) = true)) &&
  decide (∀ i l, i < l → number (x.2 i) < number (x.2 l))

theorem check_ok (x : Source s t j) :
    check x = true ↔ arranged (box x.1.1 x.1.2) number x.2 := by
  simp [check,inside,arranged,Strips.box,Strips.interval,StrictMono]

def canvas (s t : ℕ) :
    Code (fun z : Grid s t × Grid s t => inside z.1 z.2)
      (3000*(s+t+1)) := by
  let a := (Order.before s).pre
    (r:=fun j => Sum.inr (Sum.elim (fun l => Sum.inr (Sum.inl l))
      (fun l => Sum.inl (Sum.inl l)) j))
    (u:=fun z : Grid s t × Grid s t => (z.2.1,z.1.1))
    (by rintro x (i|i) <;> rfl) (bothOrder s)
  let b := (Order.before t).pre
    (r:=fun j => Sum.inr (Sum.elim (fun l => Sum.inr (Sum.inr l))
      (fun l => Sum.inl (Sum.inr l)) j))
    (u:=fun z : Grid s t × Grid s t => (z.2.2,z.1.2))
    (by rintro x (i|i) <;> rfl) (bothOrder t)
  exact (a.meet b).weaken (by omega)

def inBox (s t : ℕ) (i : Fin j) :
    Code (fun z : Source s t j => inside z.1 (z.2 i)) (3100*(s+t+1)) :=
  ((canvas s t).pre (u:=fun z : Source s t j => (z.1,z.2 i))
    (r:=fun l => Sum.inr (Sum.map id (fun b => (i,b)) l))
    (by rintro z (l|l) <;> rfl)
    (joinOrder (gridCodec s t).pins (gridCodec s t).pins)).weaken (by omega)

def rankCode (s t : ℕ) (i : Fin j) :
    Code (fun z : Source s t j => joinWord (z.2 i).1 (z.2 i).2) (6*(s+t)) := by
  apply Code.read (r:=fun l => Sum.inr (Sum.inr (i,(gridCodec s t).pins.symm l))) _ (wordOrder _)
  intro x l
  have he := (gridCodec s t).bits (x.2 i) ((gridCodec s t).pins.symm l)
  rw [Equiv.apply_symm_apply] at he
  exact he

def compare (s t : ℕ) (i l : Fin j) :
    Code (fun z : Source s t j => decide (i < l → number (z.2 i) < number (z.2 l)))
      (1300*(s+t+1)) := by
  by_cases h : i < l
  · exact ((Order.earlier (rankCode s t i) (rankCode s t l)).same
      (by intro z;simp [number,h])).weaken (by omega)
  · exact ((fixed true _).same (by intro z; simp [h])).weaken (by omega)


set_option maxHeartbeats 600000 in
def within (s t j : ℕ) :
    Code (check (s:=s) (t:=t) (j:=j))
      (500000*(j+1)^2*(s+t+1)) := by
  let c := every (Index.fin j) (v:=fun i (z : Source s t j) => inside z.1 (z.2 i))
    (inBox s t)
  let d (i : Fin j) := every (Index.fin j) (v:=fun l (z : Source s t j) =>
    decide (i < l → number (z.2 i) < number (z.2 l))) (compare s t i)
  let e := every (Index.fin j) (v:=fun i (z : Source s t j) =>
    @decide (∀ l, decide (i < l → number (z.2 i) < number (z.2 l)) = true) Fintype.decidableForallFintype) d
  exact ((c.meet e).same (by intro x;apply Bool.eq_iff_iff.mpr;simp only [check,Bool.and_eq_true,decide_eq_true_eq])).weaken
    (by simp only [Index.fin];ring_nf;omega)

def binomial (s t j : ℕ) :
    Block (fun z : Grid s t => mass (s+t) (z.1.val*z.2.val) j)
      (5000000*(j+1)^2*(s+t+1)) := by
  let c := Block.test (within s t j)
  refine ((c.average (arr (gridCodec s t) j)).same ?_).bound (by ring_nf;omega)
  intro x
  rw [←probability x.1 x.2 j,Sampling.avg]
  refine congrArg (· / _) (sum_congr rfl fun v _ => ?_)
  by_cases hv : check (x,v) = true
  · rw [if_pos hv,if_pos ((check_ok _).mp hv)]
  · rw [if_neg hv,if_neg (mt (check_ok _).mpr hv)]

end Drawing

end UnitaryQFT.Preprocessing.Wired
