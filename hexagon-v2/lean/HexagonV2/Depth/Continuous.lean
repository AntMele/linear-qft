import HexagonV2.Depth.Lower

/-!
# An unrestricted local gate alphabet

Each instruction chooses at most two physical wires and any complex
unitary on them. We prove that tensoring the identity on the complement
meets the hypotheses used in the lower bound.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

structure AnyGate (w : ℕ) where
  wires : Finset (Fin w)
  small : wires.card ≤ 2
  matrix : Sq (↥wires → Bool)
  unitary : IsIso matrix

variable {w : ℕ}

namespace AnyGate
variable (g : AnyGate w)

def split : (Fin w → Bool) ≃ ((↥g.wires → Bool) × ({i // i ∉ g.wires} → Bool)) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ g.wires) (fun _ => Bool)

def action : Sq (Fin w → Bool) :=
  (onLeft g.matrix ({i // i ∉ g.wires} → Bool)).submatrix g.split g.split

theorem iso : IsIso g.action := by
  apply isIso_gram
  rw [action,conjTranspose_submatrix,submatrix_mul_equiv,(g.unitary.onLeft _).gram]
  ext i j
  simp [submatrix_apply,Matrix.one_apply]

theorem formula (x y : Fin w → Bool) :
    g.action x y = if (g.split x).2 = (g.split y).2
      then g.matrix (g.split x).1 (g.split y).1 else 0 := by
  rw [action,submatrix_apply]
  exact onLeft_apply g.matrix _ _ _ _

theorem support : Supported g.wires g.action := by
  constructor
  · intro x y he i hi
    rw [formula] at he
    split at he
    · rename_i h; exact congrFun h ⟨i,hi⟩
    · exact (he rfl).elim
  · intro b hb x y
    have left (z) : (g.split (Precision.mix b z)).1 = (g.split z).1 := by
      funext i
      change Bool.xor (b i.val) (z i.val) = z i.val
      rw [hb _ i.property,Bool.false_xor]
    have right : (g.split (Precision.mix b x)).2 = (g.split (Precision.mix b y)).2 ↔
        (g.split x).2 = (g.split y).2 := by
      constructor
      · intro h; funext i
        have hh : Bool.xor (b i.val) (x i.val) = Bool.xor (b i.val) (y i.val) := congrFun h i
        change x i.val = y i.val
        simpa using hh
      · intro h; funext i
        exact congrArg (fun t => Bool.xor (b i.val) t) (congrFun h i)
    simp only [formula,left,right]

def model (w : ℕ) : Model (AnyGate w) w :=
  ⟨wires,action,small,iso,support⟩

end AnyGate

/-- This counts depth and two-qubit gates with arbitrary single-qubit
operations. The number of work qubits is unrestricted. -/
theorem continuous_lower {A : Type} [Reg A] [Fintype A] [DecidableEq A]
    {a n : ℕ} {V : Sq A} {ε : ℝ} (e : Pos A ≃ Fin w)
    (ls : List (List (AnyGate (w+a))))
    (hl : ∀ l ∈ ls, l.Pairwise (fun i j => Disjoint i.wires j.wires))
    (T : Target n V) (he : ε < 1)
    (hd : Process.diamond (dataChannel e ((AnyGate.model _).eval ls.flatten))
      (Process.single V) ≤ ε) :
    n/2 ≤ 12 * 2^ls.length ∧ n/2 ≤ 12 + (ls.flatten.map (fun g => g.wires.card-1)).sum :=
  arbitrary_lower (AnyGate.model _) ls hl T he hd

end HexagonV2
