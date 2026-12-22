import HexagonV2.Lookup.Address

/-!
# Returning to the original registers

The same circuit computes the mask with its table input set to zero.
Every correctly described query has the same mask on every table.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

namespace Setup

variable (P : Setup q d n u a b c)

abbrev Request (P : Setup q d n u a b c) (k : ℕ) := Queries k (q+d) × P.Coins

def opening (v : P.Request k) := (readdress q d n v.1,v.2)

def verify (z : P.Request k × Word (2^(q+d))) : Bool :=
  (P.run (P.opening z.1,partition q d z.2)).1

def charge (z : P.Request k) : P.Coins := (P.run (P.opening z,zeros _)).2

theorem verify_spec (hk : k ≤ 2^q) (hn : 2^q ≤ n) (x : Queries k (q+d)) (r : P.Coins)
    (y : Word (2^(q+d))) :
    P.verify ((x,r),y) = true ↔
      Fits (P.mask (readdress q d n x)) (P.expected (readdress q d n x)) r ∧ Answers x y := by
  have hp := (readdress_population x (hk.trans hn)).trans_le ((population_le x).trans hk)
  exact (P.valid hp (partition q d y) r).trans (and_congr_right fun _ =>
    readdress_ok x (hk.trans hn) y)

theorem charge_spec (hk : k ≤ 2^q) (hn : 2^q ≤ n) (x : Queries k (q+d)) (r : P.Coins)
    (hr : Fits (P.mask (readdress q d n x)) (P.expected (readdress q d n x)) r) :
    P.charge (x,r) = P.mask (readdress q d n x) := by
  have hp := (readdress_population x (hk.trans hn)).trans_le ((population_le x).trans hk)
  exact (P.correct hp _ r hr).1

theorem finished_cost (a b c : ℕ) :
    ∃ r : ℕ, ∀ {q d n u : ℕ} (P : Setup q d n u a b c) (k : ℕ),
      Shape q d n u →
      Cost (volume n d u) (u+1) r (P.verify (k:=k)) ∧
      Cost (volume n d u) (u+1) r (P.charge (k:=k)) := by
  obtain ⟨r,hr⟩ := cost a b c
  refine ⟨?e,fun {q d n u} P k h => ?_⟩
  swap
  have s := h.scale
  have hx := (readdress_cost h k).tensor (Cost.copy s (P.width_le h))
  have hy := Cost.pick s (partition_pick q d) h.segments
  have hz := Cost.const s (P.Request k) (zeros _) h.segments
  constructor
  · exact ((hx.tensor hy).seq (hr P h)).fst s
  · exact ((hx.fork hz).seq (hr P h)).snd s

end Setup

end HexagonV2.Lookup
