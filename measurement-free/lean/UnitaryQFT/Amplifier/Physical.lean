import UnitaryQFT.Amplifier.Sign
import UnitaryQFT.Listing.Pad
import UnitaryQFT.Circuit.Amplify

/-! Work with the entire unitary between reflections. In particular its action is specified on inputs with nonzero work registers. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open LinearQFT.Blocks
open LinearQFT.Assembly (bit_low bit_high_join bit_out)
open scoped Matrix.Norms.L2Operator

variable {n w v : ℕ} {A : Type} [Fintype A] [DecidableEq A]

theorem exact_iff {gs : List (Gate n)} {x y : A → State n} {U : Sq A} :
    Acts gs x y U 0 ↔ run gs * move x = move y * U := by
  rw [Acts,operator_error_iff _ _ le_rfl,norm_le_zero_iff,sub_eq_zero]

noncomputable def whole (e : A ≃ State n) (gs : List (Gate n)) :=
  (run gs).submatrix e e

omit [DecidableEq A] [Fintype A] in
theorem whole_apply (e : A ≃ State n) (gs : List (Gate n)) (x y : A) :
    whole e gs x y = run gs (e x) (e y) := rfl

theorem whole_spec (e : A ≃ State n) (gs : List (Gate n)) :
    Acts gs e e (whole e gs) 0 := by
  rw [exact_iff]
  ext i y
  rw [move_col,move_perm,perm_mul,whole_apply,Equiv.apply_symm_apply]

def more (v : ℕ) (gs : List (Gate n)) :=
  gs.map (Gate.relocate (Fin.castAddEmb v))

def pad (v : ℕ) (x : State n) (i : Fin (n+v)) :=
  if hi : i.val < n then x ⟨i.val,hi⟩ else false

theorem pad_on (n v : ℕ) : OnWires (Fin.castAddEmb v) (pad (n:=n) v) := by
  constructor
  · intro x i
    simp [pad]
  · intro x y i hi
    have hu : ¬ i.val < n := fun h => hi ⟨i.val,h⟩ rfl
    simp [pad,hu]

theorem pad_line (x : Word n) (v : ℕ) :
    pad v (bitsEquiv n x) = line v x := by
  funext i
  simp [pad,line,bitsEquiv_apply]

theorem add_space (e : A ≃ State n) (gs : List (Gate n)) (v : ℕ) :
    Acts (more v gs) (pad v ∘ e) (pad v ∘ e) (whole e gs) 0 :=
  (whole_spec e gs).place (pad_on n v)

noncomputable def both (n w : ℕ) : Word n × Word w ≃ State (n+w) :=
  (packOut n w).trans (bitsEquiv (n+w))

noncomputable def unit (n w : ℕ) (gs : List (Gate (n+w))) := whole (both n w) gs

theorem unit_iso (gs : List (Gate (n+w))) : IsIso (unit n w gs) :=
  (run_iso _).coords _ _

theorem both_zero (x : Word n) (w : ℕ) : both n w (x,0) = line w x := by
  funext i
  rw [both,Equiv.trans_apply,bitsEquiv_apply,bit_out]
  unfold line
  split
  · apply bit_low _ _ (by assumption)
  · rw [bit_high_join _ _ (by omega)]
    simp

theorem low_read (v : ℕ) (x : Word n) (y : Word w) :
    Listing.insert n (by omega : n+w+v = n+v+w) y (line v x) =
      line v (packOut n w (x,y)) := by
  funext i
  simp only [Listing.insert,line,bit_out]
  by_cases h : i.val < n
  · simp [h,show i.val<n+w by omega,show i.val<n+v by omega,bit_low y x h]
  · by_cases hi : i.val < n+w
    · simp [h,hi,bit_high_join y x (le_of_not_gt h)]
    · simp [h,hi,show ¬ i.val - w < n by omega]

theorem high_read (v : ℕ) (x : Word n) (y : Word w) :
    Listing.insert 0 (by omega : n+w+v = w+v+n) x (line v y) =
      line v (packOut n w (x,y)) := by
  funext i
  simp only [Listing.insert,line,bit_out]
  by_cases h : i.val < n
  · simp [h,show i.val<n+w by omega,bit_low y x h]
  · simp [h,bit_high_join y x (le_of_not_gt h),
        show (i.val-n < w) = (i.val < n+w) by apply propext;omega]

end UnitaryQFT.Preprocessing.Amplifier
