import UnitaryQFT.Routing.Window

/-! Request a digit only for a long factor in an occupied slot. All other slots contribute zero to the sum of the requested positions. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Routing

open BitPlans BitPlans.Code Strips Drawing Lottery Events Compact
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}


variable {c : Machine}

def constants (p k h : ℕ) : Digits.Data :=
  ⟨⟨fun _ => (Strips.prepare (k+h) p).out.correction,2^p⟩,⟨0,0⟩⟩

def blank (w : ℕ) : Digits.Cell w := (true,0,(false,false),0)

def query (w : ℕ) (u : Bool) (x : Choice p) : Digits.Cell w :=
  (true,0,x.2.1,if u && x.1 then (x.2.2.val : Word w) else 0)

def queries (w : ℕ) (x : Ledger n p s t) : Digits.Requests (Select.slots w) w :=
  fun i => if a : i.val < n then query w (x.1.1 ⟨i.val,a⟩) (x.2 ⟨i.val,a⟩).1 else blank w

def lookup (c : Machine) (w h : ℕ) (x : Ledger n p s t) :=
  Digits.answers c (constants p (s+t) h) 0 w (Select.cutoff w) (Select.quota w) (queries w x)

theorem load_le (b k w : ℕ) (u : Bool) (x : Choice p) :
    Digits.load (query w u x) ≤ if u then Strips.price k b (Lottery.select x) else 0 := by
  obtain ⟨f,v⟩ := x
  cases u <;> cases f <;>
    simp only [Digits.load,query,Lottery.select,Strips.price,Bool.true_and,Bool.false_and,
      Bool.false_eq_true,if_false,if_true,ZMod.val_zero,zero_add,Nat.zero_le,le_refl]
  rw [ZMod.val_natCast]
  have := Nat.mod_le v.2.val (2^w)
  omega

theorem loads (hw : Window c n p w) (x : Ledger n p s t) (b : ℕ) :
    ∑ i, Digits.load (queries w x i) ≤ Events.debit b x.1 x.2 := by
  let f := fun i => Digits.load (queries w x i)
  have he (i : Fin (Select.slots w)) : Digits.load (queries w x i) =
      if i.val < n then f i else 0 := by
    by_cases hi : i.val < n
    · rw [if_pos hi]
    · simp [queries,hi,Digits.load,blank]
  rw [sum_congr rfl (fun i _ => he i),Slot.active_sum hw.enough f]
  refine sum_le_sum fun i _ => ?_
  dsimp only [f,queries,Fin.castLE]
  rw [dif_pos i.isLt]
  exact load_le _ _ _ _ _

theorem lookup_ok (hw : Window c n p w) (x : Ledger n p s t)
    (hd : Events.debit b x.1 x.2 ≤ 3*2^p) (i : Fin n) (hi : x.1.1 i) (hz : (x.2 i).1.1) :
    lookup c w h x (i.castLE hw.enough) =
      Digits.present (Strips.prepare (s+t+h) p).out.correction (2^p) (x.2 i).1.2.1
        (x.2 i).1.2.2.val := by
  have hp := hw.more
  have h₀ : 2^p ≤ 2^w := Nat.pow_le_pow_right (by decide) (by omega)
  have hf : (x.2 i).1.2.2.val < 2^w := (ZMod.val_lt _).trans_le h₀
  have hl := (loads hw x b).trans (hd.trans hw.space)
  unfold lookup Select.quota
  rw [Digits.answer_ok (s:=0) (r:=Select.cutoff w) c (constants p (s+t) h) h₀ (by simp) _ hl]
  dsimp only [queries,Fin.castLE]
  rw [dif_pos i.isLt]
  simp only [Digits.target,Digits.intended,constants,query,hi,hz,Bool.true_and,if_true,
    ZMod.val_zero,ZMod.val_natCast,Nat.mod_eq_of_lt hf]
  simp

end Routing

end UnitaryQFT.Preprocessing.Wired
