import UnitaryQFT.Listing.Join

/-! Hadamards on all wires of a specified register. Their inverse
will clear the extra plus states produced by a padded transform. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n w : ℕ}

def spread (n : ℕ) : List (Gate n) := (List.finRange n).map Gate.H

theorem spread_length (n : ℕ) : (spread n).length = n := by simp [spread]

def addBit (b : Bool) (x : State n) : State (n+1) := Fin.cons b x

theorem addBit_frame (n : ℕ) : Frame (Fin.succEmb n) addBit := by
  constructor
  · intro b
    constructor
    · intro x i
      simp [addBit]
    · intro x y k hk
      cases k using Fin.cases with
      | zero => rfl
      | succ i => exact False.elim (hk i rfl)
  · exact (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).injective

theorem addBit_update (b : Bool) (x : State (n+1)) :
    Function.update x 0 b = addBit b (Fin.tail x) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_self]; rfl
  | succ i => simp [addBit,Fin.tail]

theorem on_tail (gs : List (Gate n)) (x y : State (n+1)) (b : Bool) :
    run (gs.map (Gate.relocate (Fin.succEmb n))) x (Function.update y 0 b) =
    if x 0 = b then run gs (Fin.tail x) (Fin.tail y) else 0 := by
  have hh := congrArg (fun M => M x (b,Fin.tail y)) ((addBit_frame n).commutes gs)
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  have he : Function.uncurry (addBit (n:=n)) = e := rfl
  dsimp only at hh
  rw [move_col,he,move_perm,perm_mul,onRight_apply] at hh
  rw [addBit_update]
  exact hh

theorem spread_entries (n : ℕ) (x y : State n) :
    run (spread n) x y = ∏ i, hadamard (x i) (y i) := by
  induction n with
  | zero => simp [spread,run,Subsingleton.elim x y]
  | succ n ih =>
    have eq : spread (n+1) =
        Gate.H 0 :: (spread n).map (Gate.relocate (Fin.succEmb n)) := by
      simp only [spread,List.finRange_succ,List.map_cons,List.map_map]
      rfl
    rw [eq,run,Matrix.mul_apply,Fin.prod_univ_succ]
    simp only [Seed.had_column,mul_add,Finset.sum_add_distrib,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,on_tail, ih]
    cases hx : x 0 <;> cases hy : y 0 <;> simp [LinearQFT.hadamard,Fin.tail,mul_comm]

noncomputable def plusGate (n : ℕ) : Sq (Word n) :=
  (run (spread n)).submatrix (bitsEquiv n) (bitsEquiv n)

theorem plus_iso (n : ℕ) : IsIso (plusGate n) := (run_iso _).coords _ _

theorem plus_zero (n : ℕ) : plusGate n *ᵥ basis 0 = plus n := by
  funext i
  simp only [mul_basis,plusGate,submatrix_apply,spread_entries]
  simp [bitsEquiv_apply,LinearQFT.hadamard,plus,sc_digits n]

end UnitaryQFT.Preprocessing.Listing
