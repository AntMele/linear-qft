import UnitaryQFT.Listing.Branches
import UnitaryQFT.Listing.Scan

/-! Place the control on wire zero, shift every other wire up one
position, and reserve the last wire for the controlled phase gates. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}

variable {w : ℕ}

def front (n w : ℕ) : Site (n+w) (1+n+(w+1)) where
  data := ⟨fun i => ⟨1+i.val,by omega⟩,fun i j h => by
    have hh := congrArg Fin.val h
    apply Fin.ext
    dsimp only at hh
    omega⟩
  flag := ⟨0,by omega⟩
  temp := ⟨1+(n+w),by omega⟩
  sep := by simp
  control i := by simp
  clean i := by
    intro h
    have hh : 1+i.val = 1+(n+w) := congrArg (@Fin.val (1+n+(w+1))) h
    omega

def attach (n w : ℕ) (b : Bool) (x : State (n+w)) (j : Fin (1+n+(w+1))) : Bool :=
  if j.val = 0 then b else if h : j.val-1 < n+w then x ⟨j.val-1,h⟩ else false

theorem front_uses (n w : ℕ) : Uses (front n w) (attach n w) := by
  constructor
  · intro b
    constructor
    · intro x i
      simp [front,attach]
    · intro x y j hj
      unfold attach
      split
      · rfl
      split
      · next h =>
        exfalso
        apply hj ⟨j.val-1,h⟩
        apply Fin.ext
        change 1 + (j.val-1) = j.val
        omega
      · rfl
  · intros; rfl
  · intro b y; simp [front,attach]

theorem attach_config (n w : ℕ) :
    (fun z : Bool × Word n => attach n w z.1 (line w z.2)) =
    config (controlledWires n) (w+1) := by
  funext z i
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      have hz : j = 0 := Subsingleton.elim _ _
      subst j
      simp [config,controlledWires,attach]
      rfl
    | inr j =>
      simp [config,controlledWires,attach,line,show j.val < n+w by omega]
      rfl
  | inr j =>
    simp [config,attach,line]
    omega

def withControl (gs : List (Gate (n+w))) := compile (front n w) gs

theorem withControl_spec (gs : List (Gate (n+w))) {U : Sq (Word n)} {d : ℝ} (hd : 0 ≤ d)
    (h : Acts gs (line w) (line w) U d) :
    let v := config (controlledWires n) (w+1)
    Acts (withControl gs) v v (ctrl U) d := by
  have he := controlled (front_uses n w) hd h
  dsimp only at he
  rw [attach_config] at he
  exact he

theorem withControl_size (gs : List (Gate (n+w))) :
    (withControl gs).length ≤ 75 * gs.length := size _ _

end Control
end UnitaryQFT.Preprocessing.Listing
