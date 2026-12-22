import UnitaryQFT.Order.Table

/-! Mark an address if it occurs at least once in the request list. Use the requests as headers carrying the value true, and look up all the addresses in parallel. -/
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


abbrev Addresses (m q : ℕ) := Fin m → Word q

def asWord (i : Fin (2^q)) : Word q := i.val

def asIndex (i : Word q) : Fin (2^q) := ⟨i.val,ZMod.val_lt _⟩

@[simp] theorem index_word (i : Fin (2^q)) : asIndex (asWord i) = i :=
  Fin.ext (ZMod.val_natCast_of_lt i.isLt)

@[simp] theorem word_index (i : Word q) : asWord (asIndex i) = i := ZMod.natCast_zmod_val i

def hit (x : Addresses m q) (a : Word q) := decide (∃ i, x i = a)

def hits (x : Addresses m q) (j : Fin (2^q)) := hit x (asWord j)

theorem sparse (x : Addresses m q) :
    (Compact.support (hits x)).card ≤ m := by
  have hh : Compact.support (hits x) ⊆ univ.image (fun i => asIndex (x i)) := by
    intro i hi
    have := (Compact.active ..).mp hi
    obtain ⟨j,hj⟩ := of_decide_eq_true this
    exact mem_image.mpr ⟨j,mem_univ _,by rw [hj,index_word]⟩
  exact (card_le_card hh).trans (card_image_le.trans (by simp))

theorem has_hit (x : Addresses m q) (i : Fin m) : hits x (asIndex (x i)) = true := by
  simp only [hits,word_index,hit,decide_eq_true_eq]
  exact ⟨i,rfl⟩

def markTable (x : Addresses m q) : Table m (2^q) q Bool :=
  (fun i => (x i,false,true),asWord)

theorem marked (x : Addresses m q) : Encodes (markTable x).1 (hit x) := by
  refine ⟨fun i _ => (decide_eq_true (show ∃ j, x j = x i from ⟨i,rfl⟩)).symm,?_⟩
  intro j hj
  simp only [hit,zeros_bool,ne_eq,Bool.not_eq_false,decide_eq_true_eq] at hj
  obtain ⟨i,hi⟩ := hj
  exact ⟨i,rfl,hi⟩

def markInput (m q : ℕ) :
    Code (markTable (m:=m) (q:=q)) (6*(m*(q+(1+1))+2^q*q)) := by
  let r : Read (Addresses m q) (Table m (2^q) q Bool) :=
    Sum.elim (fun j => Sum.elim (fun i => Sum.inr (j.1,i))
      (Sum.elim (fun _ => Sum.inl false) (fun _ => Sum.inl true)) j.2)
      (fun p => Sum.inl (p.1.val.testBit p.2.val))
  refine Code.read (r:=r) ?_ (joinOrder (arr (rowOrder boolOrder q) m) (arr (wordOrder q) (2^q)))
  rintro x (⟨j,i|i|i⟩|⟨j,i⟩)
  · rfl
  · rfl
  · rfl
  · exact bit_cast j.val i.isLt

def markCost (u q : ℕ) := 2^u*(u+1)^2*(2200000*(q+u+2))

theorem mark_budget (h : m+2^q ≤ 2^u) :
    m*(q+(1+1))+2^q*q+6*(m*(q+(1+1))+2^q*q)+cost u q 1 ≤ markCost u q := by
  have hw := Nat.mul_le_mul_right q h
  unfold cost markCost
  have hm := (Nat.le_add_right _ _).trans h
  generalize 2^u = N at hm hw ⊢
  generalize 2^q = M at hw ⊢
  ring_nf at hw ⊢
  omega

set_option maxHeartbeats 1500000 in
def markAll (q u : ℕ) (h : m+2^q ≤ 2^u) :
    Code (hits (m:=m) (q:=q)) (markCost u q) := by
  let e := joinOrder (arr (rowOrder boolOrder q) m) (arr (wordOrder q) (2^q))
  refine (((markInput m q).thenDo e (queryCode boolOrder q h)).same
    (v:=hits) (fun x => funext (query_ok boolOrder h (z:=markTable x) (marked x)))).weaken ?_
  exact mark_budget h

end Order

end UnitaryQFT.Preprocessing.Wired
