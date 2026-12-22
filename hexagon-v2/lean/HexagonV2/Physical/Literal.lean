import HexagonV2.Physical.Copy
import HexagonV2.Checks.Seeds

/-!
# Reading a scheduled gate list without changing its depth
-/

noncomputable section
namespace HexagonV2.Physical
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired HexagonV2.Schedule
open scoped Kronecker

variable {A B : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {n a b g h d t : ℕ} {U V : Sq A}

open UnitaryQFT.Preprocessing.Listing HexagonV2.Checks

theorem literal {l : List (Gate n)} (hl : Scheduled l d) : Builds (run l) l.length d := by
  let e : Pos (Word n) ≃ Fin n := Equiv.refl _
  have hh := from_list (a:=0) (A:=Word n) e (l:=l) (Nat.zero_le _) le_rfl hl
  have hw : config (A:=Word n) e 0 = (bitsEquiv n) := by
    funext x i
    exact (initial_holds (A:=Word n) e 0).read x i
  rw [hw] at hh
  have hr := hh.view (bits_layout (Word n)).symm
  convert hr using 1
  ext x y
  change _ = run l (bitsEquiv n ((bitsEquiv n).symm x)) (bitsEquiv n ((bitsEquiv n).symm y))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem prepare_word (s : ℕ) {l : List (Gate (s+a))} (hl : l.length ≤ g) :
    Builds (wordUnit (s:=s) (a:=a) l) g g :=
  ((literal (serial l hl)).view (HexagonV2.layout (plainWires s))).mono hl le_rfl

end HexagonV2.Physical
