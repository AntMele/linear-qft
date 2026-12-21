import UnitaryQFT.Wired.CarryScan

/-! A single initialized bit suffices to add two arbitrary words modulo two to their width. Running the inverse list subtracts the source word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Resource
namespace Ripple

theorem scan_has (s : ℕ) : Has (scan s) (move carryAdd) := by
  induction s with
  | zero =>
    have h (x : Word 0) : x = 0 := by
      apply bit_ext
      exact fun i => Fin.elim0 i
    have hc : Has (scan 0) (move id) := by
      have e : scan 0 = empty _ := by
        unfold scan empty
        simp
      rw [e]
      exact empty_move _
    apply hc.changeMove
    rintro ⟨⟨a,b⟩,c⟩
    change ((a,b),c) = ((a,withCarry a b c),c)
    rw [h (withCarry a b c),h b]
  | succ s ih => rw [scan_succ]; exact expand_has ih

theorem scan_len {s n : ℕ} (p : Place (Pair s × Bool) n 0) :
    ((scan s).emit p).length = 78*s := by
  have he (i : Fin s) : (up.emit (digit p i)).length = 39 := rfl
  have hd (i : Fin s) : (down.emit (digit p i)).length = 39 := rfl
  simp [scan,List.length_flatMap,he,hd]
  omega

theorem scan_size (s : ℕ) : Size (scan s) (78*s) :=
  ⟨Nat.zero_le _,fun p => le_of_eq (scan_len p)⟩
end Ripple

def add (s : ℕ) : Circuit (Pair s) := hide finOneEquiv.symm (Ripple.scan s)
def subtract (s : ℕ) : Circuit (Pair s) := adj (add s)

theorem add_has (s : ℕ) : Has (add s) (move fun z => (z.1,z.2+z.1)) :=
  (Ripple.scan_has s).hideMove finOneEquiv.symm (fun z => by rw [zeros_bool,carryAdd_false])

theorem subtract_has (s : ℕ) : Has (subtract s) (move fun z => (z.1,z.2-z.1)) := by
  apply (add_has s).inverseMove
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp only [Prod.mk.injEq]
  by_cases he : c = a
  · subst c
    simp [eq_sub_iff_add_eq,eq_comm]
  · simp [he, Ne.symm he]

theorem add_size (s : ℕ) : Size (add s) (78*s+1) :=
  (Ripple.scan_size s).hide _

theorem subtract_size (s : ℕ) : Size (subtract s) (7*(78*s+1)) :=
  (add_size s).adj

end UnitaryQFT.Preprocessing.Wired
