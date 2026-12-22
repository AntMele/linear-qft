import UnitaryQFT.Printer.RegisterOrder

/-! The reversible scan uses one address for each entry of the tape and the preceding entry when it exists. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

variable {S T U : Frame} {r : T → S}
variable {A B D : S → Type} [∀ i, Reg (A i)] [∀ i, Reg (B i)] [∀ i, Reg (D i)]
  [∀ i, Key (Pos (A i))] [∀ i, Key (Pos (B i))] [∀ i, Key (Pos (D i))]
  {m n k a b g h d : S → ℕ}
open BitPlans Replicate
variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
    [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
    {p w J L : S → ℕ} {l : ∀ i, Codec (A i) (a i)} {x : ∀ i, Codec (B i) (b i)}
    {c : Compact.Machine}

open Drawing
variable {s t j w₁ : S → ℕ}
open Strips
variable {D₀ : ℕ} {u : ∀ i, Strips.Ready (p i) (s i+t i) (h i) (b i) D₀}
open Routing Events
variable {E : ∀ i, Pos (A i) ≃ Fin (a i)} {F : ∀ i, Pos (B i) ≃ Fin (b i)}

namespace Codes

open Gaps

theorem gapStart (m : S → ℕ) (fw : FastNat S w) :
    Codes S (fun i => Gaps.cell (w i) (0 : Fin (m i+1))) := by
  simp only [Gaps.cell,Fin.cases_zero]
  apply Codes.weaken
  unfold Codes Code.read
  apply Plans.fromRead (orderWord _) fw
  sum_addresses

theorem gapNext {j : ∀ i, Fin (m i)} (fw : FastNat S w) (hj : Fast S j) :
    Codes S (fun i => Gaps.cell (w i) (j i).succ) := by
  have E : Fast S (fun i => prev (j i)) := ⟨hj.quick,hj.bound⟩
  simp only [Gaps.cell,Fin.cases_succ]
  apply Codes.weaken
  apply Codes.same
  apply Codes.select (orderWord _) fw
  · apply Codes.thenDo _ (isZero fw) (orderWord _) fw
    unfold Codes Code.read
    apply Plans.fromRead (orderWord _) fw
    exact ⟨fun l _ x => (((E.pull l).pair x).inr _).inr _⟩
  · unfold Codes Code.read
    apply Plans.fromRead (orderWord _) fw
    exact ⟨fun l _ x => ((((hj.pull l).pair x).inr _).inl _).inr _⟩
  apply Codes.minus _ (Codes.number _ (.const S 1) fw) fw
  unfold Codes Code.read
  apply Plans.fromRead (orderWord _) fw
  exact ⟨fun l _ x => (((E.pull l).pair x).inr _).inr _⟩

private theorem gapCongr {j j' : ∀ i, Fin (m i+1)} (e : ∀ i, j i = j' i)
    (v : Codes S (fun i => Gaps.cell (w i) (j' i))) :
    Codes S (fun i => Gaps.cell (w i) (j i)) := by
  rw [funext e]; exact v

theorem gapCell {j : ∀ i, Fin (m i+1)} (fw : FastNat S w) (hj : Fast S j) :
    Codes S (fun i => Gaps.cell (w i) (j i)) := by
  apply Codes.branch (P:=fun i => (j i).val = 0) (hj.val.eq (.const S 0))
  · intro T r l v
    exact gapCongr (fun i => Fin.ext (v i)) (gapStart (m ∘ r) (fw.pull l))
  intro T r l v
  let a (i : T) : Fin (m (r i)) := ⟨(j (r i)).val-1,by specialize v i; omega⟩
  have ha : Fast T a := Fast.byValue ((hj.val.pull l).sub (.const T 1))
  apply gapCongr _ (gapNext (fw.pull l) ha)
  intro i
  apply Fin.ext
  change _ = (j (r i)).val-1+1
  specialize v i
  omega

end Codes

end UnitaryQFT.Preprocessing.Wired.Printer
