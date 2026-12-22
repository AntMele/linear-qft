import UnitaryQFT.Multiplicity.Rank
import UnitaryQFT.Slot.Ordered

/-! Check consecutive entries and use a wide counter to compare the two totals without modular wraparound. -/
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


def falling (x : ListOf K p) :=
  decide (∀ j, (!decide (values x (Slot.previous j) < values x j)) = true)

theorem falling_iff (x : ListOf K p) : falling x = true ↔ Antitone (values x) := by
  simp only [falling,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,not_lt]
  constructor
  · intro h
    cases K with
    | zero => intro i;exact Fin.elim0 i
    | succ K =>
      apply Fin.antitone_iff_succ_le.mpr
      intro i
      have he : Slot.previous i.succ = i.castSucc := by ext; simp [Slot.previous]
      simpa only [he] using h i.succ
  · exact fun h i => h (show Slot.previous i ≤ i from Nat.sub_le _ _)

def fallingCode (K p : ℕ) :
    Code (falling (K:=K) (p:=p)) (70000*(K+1)*(p+1)) := by
  let c (i : Fin K) := (Wires.root (ListOf K p)).idx i
  let u (i : Fin K) := (((c (Slot.previous i)).word.both (c i).word).thenDo
    (joinOrder (wordOrder p) (wordOrder p)) (before p)).inv
  refine ((every (Index.fin K) u).same (v:=falling) ?_).weaken ?_
  · intro x;apply Bool.eq_iff_iff.mpr;simp only [falling,decide_eq_true_eq];rfl
  · change K*_+_ ≤ _;ring_nf;omega

def sumCost (K p : ℕ) := Slot.cost K (7*p+6*Slot.width p) (Slot.width p)

def sumCode (K p : ℕ) : Code (fun z : ListOf K p => (↑(degree z):Slot.Count p)) (sumCost K p) := by
  let r := Wires.root (ListOf K p)
  let a := Slot.tally (f:=fun i (x : ListOf K p) => (↑(values x i) : Slot.Count p))
    (fun i => (r.idx i).project (wordOrder p) (liftWidth p (Slot.width p)))
  exact a.same fun z => Slot.tally_eq (values z)

theorem sum_lt (h : K ≤ 2^p) (z : ListOf K p) : degree z < 2^Slot.width p :=
  Slot.fits h (values z) (fun i => (ZMod.val_lt (z i)).le)

def balanceCost (g K p : ℕ) := 7*(g*p)+sumCost g p+(7*(K*p)+sumCost K p)+
  824*Slot.width p+9+Slot.width p+34000*(Slot.width p+1)

def balanceCode (hg : g ≤ 2^p) (hk : K ≤ 2^p) :
    Code (fun z : Pair g K p => decide (degree z.1 = degree z.2)) (balanceCost g K p) := by
  let r := Wires.root (Pair g K p)
  let a := r.fst.project (arr (wordOrder p) g) (sumCode g p)
  let b := r.snd.project (arr (wordOrder p) K) (sumCode K p)
  refine (((a.minus b).thenDo (wordOrder _) (isZero _)).same
    (v:=fun z => decide (degree z.1 = degree z.2)) ?_).weaken (by unfold balanceCost;omega)
  intro z
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,sub_eq_zero]
  exact ⟨fun h => (ZMod.val_natCast_of_lt (sum_lt hg z.1)).symm.trans
    ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (sum_lt hk z.2))),
    fun h => congrArg (fun a : ℕ => (a:Slot.Count p)) h⟩

end Multiplicity

end UnitaryQFT.Preprocessing.Wired
