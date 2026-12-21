import UnitaryQFT.Listing.Wires

/-! Reverse the first n physical wires. Reversing an overlapping
pair leaves the shared block in place for the next inverse call. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n w N : ℕ}

def exchange (i j : Fin N) (h : i ≠ j) : List (Gate N) :=
  [.CNOT i j h,.CNOT j i (Ne.symm h),.CNOT i j h]

theorem exchange_run (i j : Fin N) (h : i ≠ j) :
    run (exchange i j h) = move (fun z : State N => z ∘ Equiv.swap i j) := by
  let f (i j : Fin N) (x : State N) := Function.update x j (x j ^^ x i)
  have hc (i j : Fin N) (h : i ≠ j) : (Gate.CNOT i j h).matrix = move (f i j) := rfl
  simp only [exchange,run,hc,Matrix.one_mul,move_mul]
  congr 1
  funext x k
  by_cases hk : k = i
  · subst k
    simp [f, Function.update_of_ne h]
    cases x i <;> cases x j <;> rfl
  by_cases hk' : k = j
  · subst k
    simp [f, Function.update_of_ne h,Function.update_of_ne (Ne.symm h)]
  simp [f,Function.update_of_ne hk,Function.update_of_ne hk',Equiv.swap_apply_of_ne_of_ne hk hk']

def first (w : ℕ) (i : Fin n) : Fin (n+w) := ⟨i.val,by omega⟩

theorem on_line (i j : Fin n) (w : ℕ) (z : Word n) :
    line w z ∘ Equiv.swap (first w i) (first w j) =
    line w (rewire (Equiv.swap i j) z) := by
  funext k
  by_cases hk : k.val < n
  · let r : Fin n := ⟨k.val,hk⟩
    have hs : Equiv.swap (first w i) (first w j) k = first w (Equiv.swap i j r) := by
      have hi : Function.Injective (first (n:=n) w) := fun _ _ he => Fin.ext (congrArg (@Fin.val (n+w)) he)
      change Equiv.swap _ _ (first w r) = _
      simp [Equiv.swap_apply_def,hi.eq_iff,apply_ite (first w)]
    rw [Function.comp_apply,hs]
    have read (x : Word n) (a : Fin n) : line w x (first w a) = atBit x a := by
      rw [at_word]
      simp [line,first]
    rw [read,show k = first w r from rfl, read,rewire_bit]
    rfl
  · have hi (i : Fin n) : k ≠ first w i := fun h => hk (by rw [h]; exact i.isLt)
    simp [Equiv.swap_apply_of_ne_of_ne (hi i) (hi j),line,hk]

def swapAt (n w i : ℕ) : List (Gate (n+w)) :=
  if h : i < n/2 then
    let j : Fin n := ⟨i,by omega⟩
    exchange (first w j) (first w j.rev) (by
      intro he
      have : j.val = j.rev.val := congrArg (@Fin.val (n+w)) he
      rw [rev_val] at this
      dsimp [j] at this
      omega)
  else []

def reversal (n w : ℕ) := (List.range (n/2)).flatMap (swapAt n w)

theorem part (n w k : ℕ) (hk : k ≤ n/2) :
    run ((List.range k).flatMap (swapAt n w)) * move (line (n:=n) w) =
    move (line w ∘ mirror (n:=n) k) := by
  induction k with
  | zero =>
    have hz : (mirror (n:=n) 0) = id := by
      funext x
      apply bit_ext
      intro j
      change Fin n at j
      rw [mirror_bit]
      simp
    simp [hz,run]
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append,
      Matrix.mul_assoc,ih (by omega),swapAt,dif_pos (by omega)]
    dsimp only
    rw [exchange_run,move_mul]
    congr 1
    funext z
    dsimp only [Function.comp_apply]
    rw [on_line,mirror_step _ hk _ rfl]

theorem reversal_run (n w : ℕ) :
    run (reversal n w) * move (line (n:=n) w) = move (line w ∘ reflected (n:=n)) := by
  rw [reversal,part _ _ _ le_rfl]
  exact congrArg (fun f => move (line w ∘ f)) (funext mirror_done)

theorem reversal_length (n w : ℕ) : (reversal n w).length = (n/2)*3 := by
  have he (k : ℕ) (hk : k ≤ n/2) : ((List.range k).flatMap (swapAt n w)).length = k*3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.length_append,
        ih (by omega),swapAt,dif_pos (by omega),Nat.succ_mul]
      rfl
  exact he _ le_rfl

end UnitaryQFT.Preprocessing.Listing
