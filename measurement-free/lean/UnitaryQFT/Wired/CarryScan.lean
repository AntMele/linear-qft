import UnitaryQFT.Wired.CarryLayout

/-! The generator scans the wires once in each direction. The incoming carry for the first digit has a separate wire and every later digit uses its predecessor. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Resource
variable {A : Type} [Reg A] {n s : ℕ}

theorem samePlace {p q : Place A n 0} (h : ∀ i, p.data i = q.data i) : p = q := by
  cases p
  cases q
  congr 1
  · exact funext h
  · ext i
    exact Fin.elim0 i

namespace Ripple

def incoming (i : Fin s) : Pos (Pair s × Bool) :=
  if h : i.val = 0 then .inr () else .inl (.inl ⟨i.val-1,by omega⟩)

def positions (i : Fin s) : Pos Three → Pos (Pair s × Bool)
  | .inl (.inl _) => .inl (.inl i)
  | .inl (.inr _) => .inl (.inr i)
  | .inr _ => incoming i

theorem distinct (i : Fin s) : Function.Injective (positions i) := by
  rintro ((⟨⟩|⟨⟩)|⟨⟩) ((⟨⟩|⟨⟩)|⟨⟩) h <;> try rfl
  all_goals by_cases ht : i.val = 0 <;> simp [positions,incoming,ht] at h
  all_goals
    injection h with h'
    try contradiction
  all_goals
    injection h' with h''
    have := congrArg (fun i : Fin s => i.val) h''
    dsimp only at this
    omega

def digit (p : Place (Pair s × Bool) n 0) (i : Fin s) : Place Three n 0 where
  data := p.data ∘ positions i
  one := p.one.comp (distinct i)
  aux := p.aux
  sep j := p.sep (positions i j)

def scan (s : ℕ) : Circuit (Pair s × Bool) :=
  ⟨0,fun p =>
    (List.finRange s).flatMap (fun i => up.emit (digit p i)) ++
    (List.finRange s).reverse.flatMap (fun i => down.emit (digit p i))⟩

def next (p : Place (Pair (s+1) × Bool) n 0) : Place (Pair s × Bool) n 0 :=
  ((p.rename (gatherW s)).rename (zoomW s)).left

theorem digit_next (p : Place (Pair (s+1) × Bool) n 0) (i : Fin s) :
    digit p i.succ = digit (next p) i := by
  apply samePlace
  rintro ((⟨⟩|⟨⟩)|⟨⟩)
  · rfl
  · rfl
  · change p.data (incoming i.succ) =
      p.data (gatherW s (zoomW s (.inl (incoming i))))
    congr 1
    simp only [incoming,Fin.val_succ,Nat.succ_ne_zero,↓reduceDIte]
    split
    · congr 2
      apply Fin.ext
      change i.val+1-1 = 0
      omega
    · congr 2
      apply Fin.ext
      change i.val+1-1 = i.val-1+1
      omega

theorem scan_succ (s : ℕ) : scan (s+1) = expand s (scan s) := by
  have he (n : ℕ) (p : Place (Pair (s+1) × Bool) n 0) :
      (scan (s+1)).emit p = (expand s (scan s)).emit p := by
    change (List.finRange (s+1)).flatMap (fun i => up.emit (digit p i)) ++
      (List.finRange (s+1)).reverse.flatMap (fun i => down.emit (digit p i)) =
        (up.emit (digit p 0) ++ (scan s).emit (next p)) ++ down.emit (digit p 0)
    simp only [List.finRange_succ,List.flatMap_cons,List.reverse_cons,List.flatMap_append,
      List.flatMap_map,←List.map_reverse,digit_next,List.flatMap_nil,
      List.append_nil,scan,List.append_assoc]
  exact congrArg (fun f : ∀ n, Place (Pair (s+1) × Bool) n 0 → List (Gate n) =>
    Circuit.mk (A:=Pair (s+1) × Bool) 0 (fun {n} => f n)) (funext fun n => funext (he n))

end Ripple

end UnitaryQFT.Preprocessing.Wired
