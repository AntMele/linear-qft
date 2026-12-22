import UnitaryQFT.Printer.Recursion

/-! During the classical recursion, a plan carries the sizes of its two work registers and the canonical list of gates. The circuit obtained at the last level is the one defined by the original recursion. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T : Frame} {n g : S → ℕ} {a b k f p : S → ℕ → ℕ}
    {X : S → ℕ → Type} [∀ i j, Reg (X i j)] [∀ i j, Key (Pos (X i j))]
    {c : ∀ i j, Circuit (X i j)} {e : ∀ i j, Pos (X i j) ≃ Fin (k i j)}
variable {Y : S → ℕ → Type} [∀ i j, Reg (Y i j)] [∀ i j, Key (Pos (Y i j))]
    {u : ∀ i j, Pos (X i j) ≃ Fin (a i j)} {v : ∀ i j, Pos (Y i j) ≃ Fin (b i j)}
    {t : ∀ i j, Plan (X i j) (Y i j)}

theorem Plans.iterate (fn : FastNat S n) (tn : Tiny S n)
    (ng : Narrow S g) (sz : ∀ i j, j ≤ n i → (t i j).Cost (p i j))
    (cap : ∀ i j, j ≤ n i → p i j ≤ g i)
    (price : Budget S (fun i => p i (n i)) g)
    (pins : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) →
      FastNat T (fun i => a (r i) (j i)) ∧ Order T (fun i => u (r i) (j i)) ∧
      FastNat T (fun i => b (r i) (j i)) ∧ Order T (fun i => v (r i) (j i)))
    (base : Plans S (fun i => p i 0) (fun i => t i 0))
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) →
      Plans T (fun i => p (r i) (j i)) (fun i => t (r i) (j i)) →
      Plans T (fun i => p (r i) (j i+1)) (fun i => t (r i) (j i+1))) :
    Plans S (fun i => p i (n i)) (fun i => t i (n i)) := by
  let ord (i : S) (j : ℕ) :=
    joinOrder (joinOrder (u i j) (v i j)) (wordOrder (t i j).extra)
  suffices FastNat S (fun i => (t i (n i)).extra) ∧
      Generates S (fun i => p i (n i)) (fun i => (t i (n i)).code) from ⟨this.1,this.2⟩
  apply generateLevels (c:=fun i j => (t i j).code) (f:=fun i j => (t i j).extra)
    (p:=p) (e:=ord) fn tn ng (fun i j h => (sz i j h).gates)
    (fun i j h => ⟨(sz i j h).space.trans (cap i j h),cap i j h⟩)
    price _ ⟨base.extra,base.code⟩
  · intro T r l j fj hj fe hz
    have q := step l fj hj ⟨fe,hz⟩
    exact ⟨q.extra,q.code⟩
  · intro T r l j fj hj fe
    obtain ⟨fa,ua,fb,ub⟩ := pins l fj hj
    exact ⟨(fa.add fb).add fe,((ua.join ub fa).join (orderWord _) (fa.add fb))⟩

open BitPlans
variable [∀ i j, DecidableEq (X i j)] [∀ i j, DecidableEq (Y i j)]
  {F : ∀ i j, X i j → Y i j} {z : ∀ i j, Code (F i j) (p i j)}

theorem Codes.iterate (fn : FastNat S n) (tn : Tiny S n)
    (ng : Narrow S g) (cap : ∀ i j, j ≤ n i → p i j ≤ g i)
    (price : Budget S (fun i => p i (n i)) g)
    (pins : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i ≤ n (r i)) →
      FastNat T (fun i => a (r i) (j i)) ∧ Order T (fun i => u (r i) (j i)) ∧
      FastNat T (fun i => b (r i) (j i)) ∧ Order T (fun i => v (r i) (j i)))
    (base : Codes S (fun i => z i 0))
    (step : ∀ {T : Frame} {r : T → S}, Along T S r → ∀ {j : T → ℕ},
      FastNat T j → (∀ i, j i < n (r i)) → Codes T (fun i => z (r i) (j i)) →
      Codes T (fun i => z (r i) (j i+1))) :
    Codes S (fun i => z i (n i)) :=
  Plans.iterate (t:=fun i j => (z i j).plan) (p:=p) fn tn ng
    (fun i j _ => (z i j).cost) cap price pins base.plan
    (fun h _ t ht x => (step h t ht x).plan)

end UnitaryQFT.Preprocessing.Wired.Printer
