import UnitaryQFT.Classical.RelocateCorrect

/-! Place repeated calls to a given gate list on overlapping wires.
The specification acts on the selected input bits in their specified
order, leaving all spectator bits unchanged. -/
namespace UnitaryQFT.Preprocessing.Schedule
open Matrix LinearQFT LinearQFT.Circuit
variable {n N : ℕ}

noncomputable def replace (e : Fin n ↪ Fin N) (x : Fin N → Bool)
    (y : Fin n → Bool) (k : Fin N) :=
  if h : ∃ i, e i = k then y h.choose else x k

theorem on_wires (e : Fin n ↪ Fin N) (x : Fin N → Bool) :
    OnWires e (replace e x) where
  read y i := by
    have hh : ∃ j, e j = e i := ⟨i,rfl⟩
    rw [replace,dif_pos hh,e.injective hh.choose_spec]
  extra y z k h := by simp [replace,not_exists.mpr h]

theorem unchanged (e : Fin n ↪ Fin N) (x : Fin N → Bool) : replace e x (x ∘ e) = x := by
  funext k
  rw [replace]
  split
  · next h => exact congrArg x h.choose_spec
  · rfl

noncomputable def localized (e : Fin n ↪ Fin N) (U : Sq (Fin n → Bool)) :
    Sq (Fin N → Bool) :=
  Matrix.of fun z x => ∑ y, if z = replace e x y then U y (x ∘ e) else 0

theorem relocate_correct (e : Fin n ↪ Fin N) (gs : List (Gate n)) :
    run (gs.map (Gate.relocate e)) = localized e (run gs) := by
  ext z x
  have hh := congrArg (fun M => M z (x ∘ e)) ((on_wires e x).list gs)
  dsimp only at hh
  rw [move_col, unchanged, Matrix.mul_apply] at hh
  simpa only [localized, move, Matrix.of_apply, ite_mul,one_mul,zero_mul] using hh

inductive Step (n N : ℕ) where
  | localGate (g : Gate N)
  | forward (e : Fin n ↪ Fin N)
  | backward (e : Fin n ↪ Fin N)

def expand (gs : List (Gate n)) : Step n N → List (Gate N)
  | .localGate g => [g]
  | .forward e => gs.map (Gate.relocate e)
  | .backward e => (Binary.backwards gs).map (Gate.relocate e)

noncomputable def action (U : Sq (Fin n → Bool)) : Step n N → Sq (Fin N → Bool)
  | .localGate g => g.matrix
  | .forward e => localized e U
  | .backward e => localized e Uᴴ

theorem expand_correct (gs : List (Gate n)) (s : Step n N) :
    run (expand gs s) = action (run gs) s := by
  cases s with
  | localGate g => exact run_single _
  | forward e => exact relocate_correct _ _
  | backward e => rw [expand, relocate_correct, Binary.backwards_correct, action]

def compile (gs : List (Gate n)) (ss : List (Step n N)) := ss.flatMap (expand gs)

noncomputable def execute (U : Sq (Fin n → Bool)) :
    List (Step n N) → Sq (Fin N → Bool)
  | [] => 1
  | s::ss => execute U ss * action U s

theorem correct (gs : List (Gate n)) (ss : List (Step n N)) :
    run (compile gs ss) = execute (run gs) ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    rw [show compile gs (s::ss) = expand gs s ++ compile gs ss from rfl,
      run_append, expand_correct, ih, execute]

def localCount : List (Step n N) → ℕ
  | [] => 0
  | .localGate _ :: ss => localCount ss + 1
  | _::ss => localCount ss

def callCount : List (Step n N) → ℕ
  | [] => 0
  | .localGate _ :: ss => callCount ss
  | _::ss => callCount ss + 1

theorem size (gs : List (Gate n)) (ss : List (Step n N)) :
    (compile gs ss).length ≤ localCount ss + callCount ss * (7*gs.length) := by
  induction ss with
  | nil => simp [compile,localCount,callCount]
  | cons s ss ih =>
    have := Binary.backwards_size gs
    rw [show compile gs (s::ss) = expand gs s ++ compile gs ss from rfl, List.length_append]
    cases s <;> simp only [localCount, callCount, Nat.succ_mul (callCount ss), expand, List.length_map,
      List.length_cons,List.length_nil] <;> omega

end UnitaryQFT.Preprocessing.Schedule
