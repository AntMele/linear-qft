import HexagonV2.Transport.Down

/-!
# The smallest scale

When the total multiplicity is at most one the smaller problem is
empty. Supply zero child rows and run exactly the same return board.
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

def enter (z : Source m p A) : Incoming m 0 p A :=
  (zeros (Replicate.Data 0 p A),z)

namespace Board
variable (G : Board m n 0 d b)

def leaf (p : ℕ) (A : Type) [Reg A] :
    Script (Source m p A) (Replicate.Data n p A) (Pins m d) :=
  (G.up (m:=m) (n:=0) p A).pre enter

omit [Fintype A] [DecidableEq A] in
theorem leaf_answers (x : Counts m p) (y : Fin m → A) (hy : Blank (live x) y) :
    (G.leaf p A).Answers (x,y) (ranked (G.returned x (vacant m p)) y)
      (charge d (billable x (present (vacant m p))))
      (wires G.port 1 (moving x (present (vacant m p)))) := by
  have he : enter (x,y) = (ranked (vacant m p) y,x,y) := by
    refine Prod.ext ?_ rfl
    apply Prod.ext <;> funext i <;> exact Fin.elim0 i
  apply Script.Answers.pre
  rw [he]
  exact G.up_answers (m:=m) (n:=0) x (vacant m p) y hy

theorem leaf_cost (hc : Layers d b c) (ht : Threshold a) (p : ℕ)
    (A : Type) [Reg A] [Fintype A] [DecidableEq A] {L : ℕ}
    (hm : m ≤ L) (hn : n ≤ L) :
    (G.leaf p A).One L 0 (p+width A) (single c d a) := by
  have hh := G.up_cost (m:=m) (n:=0) hc ht p A hm (Nat.zero_le _) hn
  have he := (Computes.zero (Source m p A) (Replicate.Data 0 p A)).fork
    (Computes.copy (Source m p A))
  have hs := hh.larger le_rfl le_rfl (Nat.le_add_right _ 9)
  refine hs.pre (z:=d+30) he ?_ ?_ (by omega)
  · change width (Wide m d (Full p A)) ≤ _
    rw [wide_width,full_width]
    have hw := Nat.mul_le_mul_right (d*(p+width A+1)) hm
    ring_nf at hw ⊢
    omega
  · rw [data_width,source_width]
    have hw := Nat.mul_le_mul_right (p+width A) hm
    ring_nf at hw ⊢
    omega

end Board

end HexagonV2.Transport
