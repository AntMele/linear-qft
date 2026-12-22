import HexagonV2.Transport.Pulse

/-!
# Summing the resources over binary scales

The slot counts halve at each recursive call. A constant number of
movements at each scale therefore has linear total volume. Only their
data depths add, since the broadcasts and the checks run in parallel.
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

def span (L k w c : ℕ) := c * L * (w+k+1)
def fans (w c : ℕ) := c * (Nat.clog 2 w + 1)

namespace Script
variable {X Y Z Q M : Type} [Reg X] [Reg Y] [Reg Z] [Reg Q] [Reg M]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq Q] [DecidableEq M]
  {L : ℕ}

structure Budget (P : Script X Y Q) (L k w c r : ℕ) : Prop where
  width_le : width Q ≤ c*L
  cost : P.Cost (span L k w c) (fans w c) r (time c k w)

abbrev One (P : Script X Y Q) (L k w c : ℕ) := P.Budget L k w c c
abbrev Many (P : Script X Y Q) (L k w c : ℕ) := P.Budget L k w c (c*(k+1))

variable {P : Script X Y Q} {R : Script Y Z M}

theorem Budget.mono (h : P.Budget L k w c r) (hL : L ≤ l) (hk : k ≤ u) (hw : w ≤ t)
    (hc : c ≤ a) (hr : r ≤ b) : P.Budget l u t a b := by
  have he := Nat.clog_mono_right 2 hw
  refine ⟨h.width_le.trans (Nat.mul_le_mul hc hL),h.cost.mono ?_ ?_ hr ?_⟩
  · exact Nat.mul_le_mul (Nat.mul_le_mul hc hL) (by omega)
  · exact Nat.mul_le_mul hc (by omega)
  · exact Nat.mul_le_mul hc (by omega)

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype Q] [Fintype M]

theorem One.chain (h : P.One L k w c) (j : R.One L k w a) :
    (P.seq R).One L k w (c+a) := by
  refine ⟨?_,(h.cost.seq j.cost).mono ?_ ?_ le_rfl ?_⟩
  · rw [width_prod,add_mul]
    exact Nat.add_le_add h.width_le j.width_le
  · unfold span
    exact le_of_eq (by ring)
  · unfold fans
    rw [add_mul]
    omega
  · unfold time
    rw [add_mul]
    omega

def scale (c : ℕ) := 4*c+20

omit [Fintype X] [Fintype Y] [Fintype Q] in
theorem One.start (h : P.One L k w c) : P.Many L k w (scale c) := by
  exact h.mono le_rfl le_rfl le_rfl (by unfold scale; omega)
    (by unfold scale; ring_nf; omega)

theorem One.step (h : P.One (2*L) (k+1) w c) (j : R.Many L k w (scale c)) :
    (P.seq R).Many (2*L) (k+1) w (scale c) := by
  have hw := Nat.add_le_add h.width_le j.width_le
  refine ⟨?_,(h.cost.seq j.cost).mono ?_ ?_ ?_ ?_⟩
  · rw [width_prod]
    unfold scale at hw ⊢
    ring_nf at hw ⊢
    omega
  · unfold span scale
    ring_nf
    omega
  · unfold fans scale
    ring_nf
    omega
  · unfold scale
    ring_nf
    omega
  · unfold time scale
    ring_nf
    omega

variable {V E N : Type} [Reg V] [Reg E] [Reg N] [Fintype V] [Fintype E] [Fintype N]
  [DecidableEq V] [DecidableEq E] [DecidableEq N]

theorem sandwich {P : Script X (Y × E) Q} {R : Script Y Z M} {S : Script (Z × E) V N}
    (h : P.One (2*L) (k+1) w c) (j : R.Many L k w (scale c))
    (p : S.One (2*L) (k+1) w c) (he : width E ≤ (2*L)*(w+1)) :
    (P.seq ((R.carry E).seq S)).Many (2*L) (k+1) w (scale c) := by
  have hw := Nat.add_le_add h.width_le (Nat.add_le_add j.width_le p.width_le)
  refine ⟨?_,(h.cost.seq ((j.cost.carry E).seq p.cost)).mono ?_ ?_ ?_ ?_⟩
  · rw [width_prod,width_prod]
    unfold scale at hw ⊢
    ring_nf at hw ⊢
    omega
  · unfold span scale
    ring_nf at he ⊢
    omega
  · unfold fans scale
    ring_nf
    omega
  · unfold scale
    ring_nf
    omega
  · unfold time scale
    ring_nf
    omega

end Script

end HexagonV2.Transport
