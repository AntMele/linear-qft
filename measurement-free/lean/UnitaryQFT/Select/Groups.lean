import UnitaryQFT.Select.Dense

/-! Reuse a short table in successive groups of requests. The last group is filled with dummy requests for address zero and only its actual replies are copied out. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}

variable {c : Machine}


def groups (m p : ℕ) := m / 2^p + 1

theorem capacity (m p : ℕ) : m ≤ groups m p * 2^p := by
  rw [mul_comm]
  exact (Nat.lt_mul_div_succ m (by positivity : 0 < 2^p)).le

theorem available (m p : ℕ) : groups m p * 2^p ≤ m+2^p := by
  rw [groups,add_mul,one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

def offset (i : Fin m) (p : ℕ) : Fin (groups m p) × Fin (2^p) :=
  finProdFinEquiv.symm (Fin.castLE (capacity m p) i)

def localInput (z : Input (2^p) m p) (j : Fin (groups m p)) : Input (2^p) (2^p) p :=
  (z.1,fun i => let t := finProdFinEquiv (j,i)
                if h : t.val < m then z.2 ⟨t.val,h⟩ else 0)

def splitRead (p : ℕ) (j : Fin (groups m p)) :
    Read (Input (2^p) m p) (Input (2^p) (2^p) p) :=
  Sum.elim (fun i => .inr (.inl i))
    (fun l =>
      let t := finProdFinEquiv (j,l.1)
      if h : t.val < m then .inr (.inr (⟨t.val,h⟩,l.2)) else .inl false)

theorem split_reads (m p : ℕ) (j : Fin (groups m p)) :
    Reads (splitRead (m:=m) p j) (fun x => localInput x j) := by
  rintro z (i|⟨i,l⟩)
  · rfl
  · simp only [localInput,splitRead,Sum.elim_inr,at_inr,at_array]
    split
    · rfl
    · exact bit_zero _

theorem positions (z : Input (2^p) m p) (i : Fin m) :
    extract (localInput z (offset i p).1) (offset i p).2 = extract z i := by
  simp [extract,localInput,offset,Nat.mod_add_div]

def batchCost (m p : ℕ) := 82000000*(m+2^p)*(p+2)^3

theorem group_charge (m p : ℕ) :
    groups m p*2^p+
      groups m p*(9*(7*(2^p+2^p*p)+9000000*2^p*(p+2)^3)+7*2^p)+6*m ≤ batchCost m p := by
  calc
    _ ≤ 81001000*(groups m p*2^p)*(p+2)^3+6*m := by ring_nf;omega
    _ ≤ 81001000*(m+2^p)*(p+2)^3+6*m := by
      gcongr; exact available m p
    _ ≤ _ := by unfold batchCost;ring_nf;omega

def denseMany (m p : ℕ) :
    Code (extract (s:=2^p) (m:=m) (p:=p)) (batchCost m p) := by
  let e := joinOrder (wordOrder (2^p)) (arr (wordOrder p) (2^p))
  let t := gather (Index.fin (groups m p)) (lineOrder (2^p))
    (v:=fun j z => extract (localInput (m:=m) (p:=p) z j))
    (fun j => (dense p).pre (split_reads m p j) e)
  let r : Read (Fin (groups m p) → Marks (2^p)) (Marks m) :=
    fun l => .inr ((offset l.1 p).1,((offset l.1 p).2,l.2))
  have hr : Reads r (fun x i => x (offset i p).1 (offset i p).2) := fun _ _ => rfl
  exact ((t.map hr (arr (lineOrder _) _) (lineOrder m)).same
    (v:=extract) (fun z => funext (positions z))).weaken (group_charge m p)

end Select

end UnitaryQFT.Preprocessing.Wired
