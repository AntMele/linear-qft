import HexagonV2.Transport.Compose
import HexagonV2.Transport.Single

/-!
# One step of sparse compaction

The active flag travels with its payload. The same active set
determines which ports to test and which sources to route.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

omit [Fintype A] [DecidableEq A] in
theorem split_labels (x : Marks m) (y : Fin m → A)
    (sel : Fin n → Option (Fin m)) (hs : ∀ j i, sel j = some i → x i = true) :
    splitRows (Fin n) Bool A (rows sel (fun i => (x i,y i))).2 = rows sel y := by
  apply Prod.ext
  · funext j
    cases e : sel j with
    | none => simp [splitRows,rows,e]
    | some i => simp [splitRows,rows,e,hs j i e]
  · funext j
    cases e : sel j <;> simp [splitRows,rows,e]

namespace Board
variable (G : Board m n k d b)

def compact (A : Type) [Reg A] :
    Script (Replicate.Rows m A) (Replicate.Rows n A) (Pins m d) :=
  G.pulse (splitRows (Fin m) Bool A).symm Prod.fst (fun x => (x,x))
    (splitRows (Fin n) Bool A)

omit [Fintype A] [DecidableEq A] in
theorem compact_answers (x : Marks m) (y : Fin m → A) (hy : Blank x y) :
    (G.compact A).Answers (x,y) (rows (G.link x) y)
      (charge d x) (wires G.port (k+1) x) := by
  rw [← split_labels x y (G.link x) (fun _ _ h => G.source_of_link x h)]
  refine G.pulse_answers _ _ _ _ _ x x rfl ?_
  intro i hi
  exact Prod.ext hi (hy i hi)

theorem compact_cost (hc : Layers d b c) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    {L : ℕ} (hm : m ≤ L) (hn : n ≤ L) :
    (G.compact A).One L k (width A) (allot c d 100) := by
  have hp := (Computes.copy (Replicate.Rows m A)).output (split_layout _ _ _).symm
  have hh := (Pick.fst (Marks m) (Fin m → A)).compute
  have hi := (Computes.copy (Marks m)).fork (Computes.copy (Marks m))
  have ho := (Computes.copy (Fin n → Bool × A)).output (split_layout _ _ _)
  refine G.one hc hp hh hi ho (by omega) hn (by rw [width_prod,width_bool,add_comm]) ?_ ?_ ?_
  · have h₁ := Nat.mul_le_mul_right (width A) hm
    have h₂ := Nat.mul_le_mul_right (width A) hn
    simp only [Replicate.Rows,Marks,width_prod,width_array,Fintype.card_fin,width_bool]
    ring_nf at h₁ h₂ ⊢
    omega
  · omega
  · unfold fans
    omega

end Board

end HexagonV2.Transport
