import UnitaryQFT.Amplifier.Triple
import UnitaryQFT.Amplifier.Scale

/-! Run a scalar circuit on fresh high wires. The zero block of the combined list is the old zero block multiplied by the entry of the scalar circuit at zero. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

variable {n w v : ℕ}

def productList (gs : List (Gate n)) (hs : List (Gate v)) : List (Gate (n+v)) :=
  more v gs ++ hs.map (Gate.relocate (Fin.natAddEmb n))

theorem append_on (x : State n) (v : ℕ) :
    OnWires (Fin.natAddEmb n) (fun y : State v => Fin.append x y) := by
  constructor
  · intro y i
    exact Fin.append_right _ _ _
  · intro y z i hi
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left,Fin.append_left]
    | right i => exact False.elim (hi i rfl)

theorem append_pad (x : State n) (v : ℕ) :
    Fin.append x (fun _ : Fin v => false) = pad v x := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [pad]
  | right i => simp [pad]

theorem append_iff (x y : State n) (u z : State v) :
    Fin.append x u = Fin.append y z ↔ x = y ∧ u = z := by
  refine ⟨fun h => ⟨?_,?_⟩,by rintro ⟨rfl,rfl⟩; rfl⟩
  · funext i
    simpa using congrFun h (Fin.castAdd v i)
  · funext i
    simpa using congrFun h (Fin.natAdd n i)

theorem product_entry (gs : List (Gate n)) (hs : List (Gate v)) (x y : State n) :
    run (productList gs hs) (pad v x) (pad v y) =
      run hs (fun _ => false) (fun _ => false) * run gs x y := by
  let high := hs.map (Gate.relocate (Fin.natAddEmb n))
  let z : State v := fun _ => false
  have hc (y : State n) : run high (pad v x) (pad v y) =
      if x = y then run hs z z else 0 := by
    have hh := congrArg (fun M => M (Fin.append x z) z) ((append_on y v).list hs)
    dsimp only at hh
    rw [move_col, Matrix.mul_apply] at hh
    rw [←append_pad,←append_pad]
    by_cases h : x = y <;> simpa [move,append_iff,h,ite_mul,high,z] using hh
  have h := (pad_on n v).list gs
  have he : run (productList gs hs) * move (pad (n:=n) v) =
      (run high * move (pad (n:=n) v) : Op (State n) (State (n+v))) * run gs := by
    rw [productList,more,run_append,Matrix.mul_assoc,h,←Matrix.mul_assoc]
  have hi := congrArg (fun M => M (pad v x) y) he
  dsimp only at hi
  rw [move_col,Matrix.mul_apply] at hi
  simpa [move_col,hc,ite_mul] using hi

theorem scalar_entry (m : ℕ) :
    run (scaleList m) (fun _ => false) (fun _ => false) = scaleUnit m 0 0 := by
  have h := congrArg (fun M => M (line (m+1) (0 : Word m)) 0) (exact_iff.mp (scale_spec m))
  dsimp only at h
  have hj : Function.Injective (line (n:=m) (m+1)) := by
    intro x y he
    apply (bitsEquiv m).injective
    funext i
    simpa [line,bitsEquiv_apply] using congrFun he (i.castAdd (m+1))
  have hz : line (m+1) (0 : Word m) = (fun _ => false) := by
    funext j
    simp [line]
  rw [move_col,Matrix.mul_apply] at h
  simp [move,hj.eq_iff] at h
  rw [←hz,h]

end UnitaryQFT.Preprocessing.Amplifier
