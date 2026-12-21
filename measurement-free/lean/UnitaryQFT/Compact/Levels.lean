import UnitaryQFT.Compact.Relation

/-! We reduce the number of slots by a factor of four at each level. The same marks determine both the forward route and the return route. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Compact

open BitPlans Encoder LinearQFT.Decoder
variable {m n d b k i w : ℕ}

variable {a : Ports m n d} {x : Marks m} {R : ℝ}

open LinearQFT.Expanders


namespace Network

def pack (r : Network) (u : ℕ) :
    (v : ℕ) → Records (r.slotsAt (u+v)) w → Records (r.slotsAt u) w
  | 0 => id
  | v+1 => fun x => pack r u v (move (r.ports (u+v)) (r.steps (u+v)) x)

def reply (r : Network) (u : ℕ) :
    (v : ℕ) → Marks (r.slotsAt (u+v)) × Words (r.slotsAt u) b → Words (r.slotsAt (u+v)) b
  | 0 => Prod.snd
  | v+1 => fun x =>
    let a := r.ports (u+v)
    let p := paths a (r.steps (u+v)) x.1
    back a p (reply r u v (busy a p,x.2))

theorem slots_step (r : Network) (u : ℕ) :
    r.slotsAt (u+1) = 4*r.slotsAt u := width_step _ _

theorem slots_mono (r : Network) : Monotone r.slotsAt := by
  apply monotone_nat_of_le_succ
  intro u
  rw [slots_step]
  omega

theorem preserved (r : Network) (u v : ℕ) (x : Records (r.slotsAt (u+v)) w)
    (hx : ((support x.1).card:ℝ) ≤ μ*r.slotsAt u) :
    Preserves (b:=b) x (r.pack u v x) (fun t => r.reply u v (x.1,t)) := by
  induction v with
  | zero => exact Preserves.refl _
  | succ v ih =>
    let y := move (r.ports (u+v)) (r.steps (u+v)) x
    have hc : ((support x.1).card:ℝ) ≤ μ*r.slotsAt (u+v+1) :=
      hx.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.slots_mono (by omega))) mu_pos.le)
    have h := preserves (b:=b) _ (r.steps (u+v)) x (fun i =>
      r.reaches x.1 hc i.property)
    exact h.trans (ih y ((Nat.cast_le.mpr (busy_bound _ _ x.1)).trans hx))

end Network

end Compact

end UnitaryQFT.Preprocessing.Wired
