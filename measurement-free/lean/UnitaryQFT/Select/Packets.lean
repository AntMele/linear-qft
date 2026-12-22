import UnitaryQFT.Select.Split
import UnitaryQFT.Order.Hits

/-! Pack only the table entries that are requested. Each payload travels with its original address, so the order chosen by the compactor does not matter. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Select

open BitPlans BitPlans.Code Order Compact
variable {m n d b k i w q p s v u : ℕ}


abbrev Source (m q w : ℕ) := Addresses m q × Words (2^q) w

def material (z : Source m q w) (i : Fin (2^q)) := joinWord (asWord i) (z.2 i)

def packets (z : Source m q w) : Records (2^q) (q+w) :=
  (hits z.1,material z)

def rows (q w : ℕ) (x : Records n (q+w)) : Rows n q (Word w) :=
  fun i => (upper q w (x.2 i),!x.1 i,lower q w (x.2 i))

def collapse (c : Machine) (z : Source m q w) : Table (c.size m) m q (Word w) :=
  (rows q w (c.shrink m (packets z)),z.1)

def contents (z : Source m q w) (a : Word q) :=
  if hit z.1 a then z.2 (asIndex a) else 0

def readList (z : Source m q w) (i : Fin m) := z.2 (asIndex (z.1 i))

theorem represented (c : Machine) (z : Source m q w) :
    Encodes (collapse c z).1 (contents z) := by
  let y := c.shrink m (packets z)
  obtain ⟨e,he⟩ := c.works (b:=1) m (packets z) (sparse z.1)
  have hc (j : Active (packets z).1) :
      y.2 (e j).val = joinWord (asWord j.val) (z.2 j.val) := (he j).1
  change Encodes (rows q w y) _
  constructor
  · intro j hj
    have hh : y.1 j = true := by simpa [rows] using hj
    obtain ⟨l,hl⟩ := e.surjective (⟨j,hh⟩ : Active y.1)
    have h₁ : y.2 j = joinWord (asWord l.val) (z.2 l.val) := by
      simpa only [hl] using hc l
    have hz : hit z.1 (asWord l.val) = true := l.property
    simp [rows,h₁,contents,hz]
  · intro a ha
    have ht : hit z.1 a = true := by
      by_contra ht
      simp [contents,ht] at ha
    let j : Active (packets z).1 := ⟨asIndex a,by
      change hit z.1 (asWord (asIndex a)) = true
      simpa using ht⟩
    refine ⟨(e j).val,?_,?_⟩
    · change (!y.1 (e j).val) = false
      exact by simp only [show y.1 (e j).val = true from (e j).property];rfl
    · change upper q w (y.2 (e j).val) = a
      rw [hc,high];exact word_index _

theorem retrieve (c : Machine) (h : c.size m + m ≤ 2^u) (z : Source m q w) :
    query (wordOrder w) q h (collapse c z) = readList z := by
  funext i
  rw [query_ok _ _ (represented c z)]
  have hh : hit z.1 (z.1 i) = true := decide_eq_true ⟨i,rfl⟩
  simp [contents,collapse,hh,readList]

end Select

end UnitaryQFT.Preprocessing.Wired
