import UnitaryQFT.Logic.Edges
import LinearQFT.BitCode.Explicit
import UnitaryQFT.Phases.Encoder

/-! The finite machine from the companion paper returns each destination after at most a quadratic number of bit operations in the length of the source address. The same table of instructions works at every scale. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

structure Reader where
  start : ℕ
  table : Machine

def width (r : Reader) (p : ℕ) := 2^(r.start+2*p)

theorem width_pos (r : Reader) (p : ℕ) : 0 < width r p := by unfold width; positivity

theorem width_step (r : Reader) (p : ℕ) : width r (p+1) = 4*width r p := by
  rw [width,width,show r.start+2*(p+1) = 2+(r.start+2*p) by omega,pow_add]
  rfl

def neighbor (r : Reader) (p : ℕ) (x : Fin (width r (p+1))) (k : Fin 1024) : Fin (width r p) :=
  let n := width r (p+1)
  let t := Decoder.polyCost 64 2 n
  let row := (r.table.readResult (arguments (p+1) n x k) t).1
  ⟨row % width r p,Nat.mod_lt _ (width_pos r p)⟩

noncomputable def standard (K : Seed) : Reader :=
  ⟨96*K.r,(BitCode.Lookup.program K).machine ()⟩

theorem width_eq (K : Seed) (p : ℕ) : width (standard K) p = count p K.r := by
  rw [count_power, Nat.mul_comm p]
  rfl

theorem rows_eq (K : Seed) (p : ℕ) : width (standard K) p = rows (p+1) K.r := by
  have he := rows_room (p+1) K.positive
  rw [← width_eq,width_step] at he
  omega

theorem round_cast {n m : ℕ} (h : n = m) (i : Fin m) :
    Fin.cast h (Fin.cast h.symm i) = i := by subst n; rfl

theorem neighbor_eq (K : Seed) (p : ℕ)
    (x : Fin (width (standard K) (p+1))) (k : Fin 1024) :
    Fin.cast (rows_eq K p) (neighbor (standard K) p x k) =
      K.address ((leftIndex (p+1) K.r).symm (Fin.cast (width_eq K (p+1)) x)) k := by
  let v := Fin.cast (width_eq K (p+1)) x
  let l := Fin.cast (K.regular (p+1) v).symm k
  have h := BitCode.asked K (p+1) v l
  have ht := Machine.result _ h le_rfl
  rw [K.entry] at ht
  apply Fin.ext
  change ((standard K).table.readResult
      (arguments (p+1) (width (standard K) (p+1)) x k)
      (Decoder.polyCost 64 2 (width (standard K) (p+1)))).1 % width (standard K) p = _
  have hx := congrArg (fun n => ((standard K).table.readResult (arguments (p+1) n x k)
    (Decoder.polyCost 64 2 n)).1) (width_eq K (p+1))
  dsimp only at hx
  rw [hx]
  have he := congrArg Prod.fst ht
  have heq : Fin.cast (K.regular (p+1) v) l = k := round_cast (K.regular (p+1) v) k
  rw [heq] at he
  dsimp only [v,l,Fin.coe_cast] at he
  change ((standard K).table.readResult (arguments (p+1) (count (p+1) K.r) x k)
    (Decoder.polyCost 64 2 (count (p+1) K.r))).1 =
      (K.address ((leftIndex (p+1) K.r).symm v) k).val at he
  rw [he,Nat.mod_eq_of_lt]
  rw [rows_eq]
  exact Fin.isLt _

end Encoder
end UnitaryQFT.Preprocessing.Wired
