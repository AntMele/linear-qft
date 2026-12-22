import UnitaryQFT.Multiplicity.Shape
import UnitaryQFT.Multiplicity.Slices

/-! Sort the counts in decreasing order and read the last occupied position in each row. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Multiplicity

variable {g p l k m n d s r a b i j K H q w : ℕ} {A B D I : Type}

open BitPlans BitPlans.Code Order Routing
variable {c : Compact.Machine}


abbrev ListOf (m p : ℕ) := Fin m → Word p
abbrev Pair (g K p : ℕ) := ListOf g p × ListOf K p

def values (x : ListOf g p) (i : Fin g) := (x i).val
def degree (x : ListOf g p) := ∑ i, values x i

def sort (d p : ℕ) (h : g = 2^d) :=
  sortAll (wordOrder p) (key:=id) (r:=Sum.inr) (fun _ _ => rfl) d h

def down (h : g = 2^d) (x : ListOf g p) : ListOf g p := (sort d p h).act x ∘ Fin.rev

theorem ranked (h : g = 2^d) (x : ListOf g p) :
    Permutes (values x) (values (down h x)) ∧ Antitone (values (down h x)) := by
  constructor
  · obtain ⟨e,he⟩ := (sort d p h).perm x
    exact ⟨Fin.revPerm.trans e,fun i => congrArg ZMod.val (he i.rev)⟩
  · intro i j hij
    exact (sort d p h).ordered x trivial (show j.rev ≤ i.rev by simpa using hij)

def sorting (d g p : ℕ) := g*(d+1)^2*mergePrice p p+7*(g*p)

def downCode (h : g = 2^d) (p : ℕ) :
    Code (down (p:=p) h) (sorting d g p) :=
  ((sort d p h).code.thenDo (arr (wordOrder p) _) (shuffle (wordOrder p) Fin.rev)).weaken
    (by unfold sorting;omega)

def index (q : ℕ) (x : Word p) : Word q := ↑((x - (1:ℕ)).val)

theorem index_eq {x : Word p} (h : 0 < x.val) (hk : x.val ≤ K) (hq : K ≤ 2^q) :
    (index q x).val = x.val - 1 := by
  have he : x - (1:ℕ) = (↑(x.val-1) : Word p) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
  have hx := ZMod.val_lt x
  have hx' : (↑(x.val-1) : Word p).val = x.val-1 := by
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  rw [index,he,hx',ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]

def indexCode (q p : ℕ) : Code (index (p:=p) q) (900*(p+q+1)) := by
  let a := Code.read (r:=Sum.inr) (f:=@id (Word p)) (fun _ _ => rfl) (wordOrder p)
  exact ((a.minus (number 1 p _)).thenDo (wordOrder p) (liftWidth p q)).weaken (by omega)

def look (q : ℕ) (z : Pair g K p) : ListOf g p := pick (index q ∘ z.1,z.2)

def lookupCost (c : Compact.Machine) (g K p q : ℕ) :=
  g*q+K*p+(g*(9*(7*p+900*(p+q+1))+7*q)+6*(K*p))+price c g K p q

def lookCode (h : Select.allowance c*(g+1)*(q+2)^5 ≤ 2^q) :
    Code (look (g:=g) (K:=K) (p:=p) q) (lookupCost c g K p q) := by
  let t := gather (Index.fin g) (wordOrder q) (v:=fun i (z : Pair g K p) => index q (z.1 i))
    (fun i => (indexCode q p).pre (r:=fun j => Sum.inr (Sum.inl (i,j)))
      (u:=fun z : Pair g K p => z.1 i) (fun _ _ => rfl) (wordOrder p))
  let v := Code.read (r:=fun j => Sum.inr (Sum.inr j))
    (f:=@Prod.snd (ListOf g p) (ListOf K p)) (fun _ _ => rfl) (arr (wordOrder p) _)
  exact ((t.both v).thenDo (joinOrder (arr (wordOrder q) g) (arr (wordOrder p) K))
    (readWords h))

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
