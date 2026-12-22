import UnitaryQFT.Order.Lookup

/-! Insert the table and all the requests in one array. Extra rows have the request bit set, so padding cannot create spurious headers. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Order

open BitPlans BitPlans.Code
variable {A B I : Type} [Reg A] [Reg B] [Fintype I] [DecidableEq I]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n w q a b k t u : ℕ}

variable {m : ℕ}


abbrev Table (n m q : ℕ) (A : Type) := Rows n q A × (Fin m → Word q)

def insertRows (u : ℕ) (z : Table n m q A) (i : Fin (2^u)) : Row q A :=
  if h : i.val < n then z.1 ⟨i.val,h⟩ else
    (if h : i.val-n < m then z.2 ⟨i.val-n,h⟩ else 0,true,zeros A)

def lookupID (hn : n+m ≤ 2^u) (i : Fin m) : Fin (2^u) :=
  ⟨n+i.val,by omega⟩

omit [Fintype A] [DecidableEq A] in
theorem address (hn : n+m ≤ 2^u) (z : Table n m q A) (i : Fin m) :
    (insertRows u z (lookupID hn i)).1 = z.2 i := by
  simp [insertRows,lookupID]

def Encodes (s : Rows n q A) (v : Word q → A) : Prop :=
  (∀ i, (s i).2.1 = false → (s i).2.2 = v (s i).1) ∧
  ∀ j, v j ≠ zeros A → ∃ i, (s i).2.1 = false ∧ (s i).1 = j

omit [Fintype A] [DecidableEq A] in
theorem supplied (hn : n+m ≤ 2^u) {z : Table n m q A} {v : Word q → A}
    (h : Encodes z.1 v) : Supplied (insertRows u z) v := by
  constructor
  · intro i
    unfold insertRows
    split
    · exact h.1 _
    · simp
  · intro i hi
    obtain ⟨j,hj,hk⟩ := h.2 _ hi
    refine ⟨⟨j.val,by omega⟩,?_⟩
    rw [show insertRows u z ⟨j.val,by omega⟩ = z.1 j by simp [insertRows]]
    exact ⟨hj,hk⟩

def rowRead (n m q u : ℕ) (A : Type) [Reg A] :
    Read (Table n m q A) (Rows (2^u) q A) := fun j =>
  if h : j.1.val < n then .inr (.inl (⟨j.1.val,h⟩,j.2)) else
    Sum.elim (fun v => if h : j.1.val-n < m then .inr (.inr (⟨j.1.val-n,h⟩,v))
      else .inl false) (Sum.elim (fun _ => .inl true) (fun _ => .inl false)) j.2

theorem inserted (n m q u : ℕ) (A : Type) [Reg A] : Reads (rowRead n m q u A) (insertRows u) := by
  rintro z ⟨i,p⟩
  change atBit (insertRows u z i) p = _
  by_cases h : i.val < n
  · simp only [rowRead,insertRows,dif_pos h,Sum.elim_inr];rfl
  · simp only [rowRead,insertRows,dif_neg h]
    rcases p with p|p|p
    · by_cases ht : i.val-n < m
      · simp only [Sum.elim_inl,dif_pos ht,Sum.elim_inr];rfl
      · simp only [Sum.elim_inl,dif_neg ht]
        exact bit_zero _
    · rfl
    · exact at_zero _

@[inline] def query (e : Pos A ≃ Fin a) (q : ℕ) (hn : n+m ≤ 2^u)
    (z : Table n m q A) (i : Fin m) :=
  (lookup e u q rfl).act (insertRows u z) (lookupID hn i)

theorem query_ok (e : Pos A ≃ Fin a) (hn : n+m ≤ 2^u) {z : Table n m q A} {v : Word q → A}
    (h : Encodes z.1 v) (i : Fin m) : query e q hn z i = v (z.2 i) :=
  (lookup_ok e rfl (supplied hn h) _).trans (congrArg v (address hn z i))

def cost (u q a : ℕ) := 2^u*(u+1)^2*(2100000*(q+a+u+1))

@[inline] def queryCode (e : Pos A ≃ Fin a) (q : ℕ) (hn : n+m ≤ 2^u) :
    Code (query e q hn) (cost u q a) := by
  let d := arr (rowOrder e q) (2^u)
  let c := (lookupCode e u q rfl).pre (inserted n m q u A) d
  refine (c.thenDo (arr e _) (shuffle e (lookupID hn))).weaken ?_
  have h := Nat.mul_le_mul_right a (show m ≤ 2^u by omega)
  unfold budget cost;ring_nf at h ⊢;omega

end Order

end UnitaryQFT.Preprocessing.Wired
