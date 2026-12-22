import UnitaryQFT.Small.Guess
import UnitaryQFT.BitPlans.Quantify

/-! A single list can be tried at every position. Each trial has a size bound even before we know which function the list computes. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open BitPlans

namespace Trials

variable {A : Type} [Reg A] {n k : ℕ} {p : Fin k → Plan A Bool}
variable {f : Fin k → A → Bool}

def one (p : Fin k → Plan A Bool) (i : Fin k) : Circuit (A × (Fin k → Bool)) :=
  slot i ((p i).act boolOrder (copy boolOrder (readsId Bool)))

theorem one_size (hp : ∀ i, (p i).Cost n) (i : Fin k) :
    Size (one p i) (9*n+7) :=
  (((hp i).act (copy_size boolOrder (readsId Bool)) boolOrder).mono (by omega :
      _ ≤ 9*n+7)).slot _

def vector (p : Fin k → Plan A Bool) (n : ℕ) (hp : ∀ i, (p i).Cost n) :
    Plan A (Fin k → Bool) :=
  Plan.clean (pool (9*n+7) k (one p) (fun j => (one_size hp j).space))

theorem vector_cost (hp : ∀ i, (p i).Cost n) :
    (vector p n hp).Cost (k*(9*n+7)) := Plan.clean_cost (pool_size _ (one_size hp) le_rfl)

theorem vector_has [DecidableEq A] [Fintype A] (hp : ∀ i, (p i).Cost n)
    (hf : ∀ i, (p i).Computes (f i)) :
    (vector p n hp).Computes (fun x i => f i x) :=
  (Code.vector (Index.fin k) (v:=f) (n:=n) (fun i => ⟨p i,hf i,hp i⟩)).correct

def allTrue (k : ℕ) : Code (fun z : Fin k → Bool => decide (∀ i, z i = true))
    (k*(9*6+34288)+34100) :=
  (Code.every (Index.fin k) (v:=fun i (z : Fin k → Bool) => z i)
    (fun i => Code.entry (reads_id (Fin k → Bool)) i)).same (by
      intro z; apply Bool.eq_iff_iff.mpr; simp)

def accept (p : Fin k → Plan A Bool) (n : ℕ) (hp : ∀ i, (p i).Cost n) : Plan A Bool :=
  (vector p n hp).chain (Code.flags (Index.fin k)) (allTrue k).plan

theorem accept_cost (hp : ∀ i, (p i).Cost n) :
    (accept p n hp).Cost (k*(9*n+34350)+34100) := by
  refine ((vector_cost hp).chain (allTrue k).cost (Code.flags (Index.fin k))).mono ?_
  change k + k*(9*n+7) + _ ≤ _
  ring_nf;omega

theorem accept_has [DecidableEq A] [Fintype A] (hp : ∀ i, (p i).Cost n)
    (hf : ∀ i, (p i).Computes (f i)) :
    (accept p n hp).Computes (fun x => decide (∀ i, f i x = true)) :=
  (vector_has hp hf).chain (allTrue k).correct (Code.flags (Index.fin k))

end Trials

end Small

end UnitaryQFT.Preprocessing.Wired
