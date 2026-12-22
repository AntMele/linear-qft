import HexagonV2.Switch.Fanout
import HexagonV2.Arithmetic.CompareWord
import HexagonV2.Arithmetic.Test

/-!
# Selecting between two registers

A single fanout distributes the control bit. All the bitwise selections
then run in parallel, so the depth is logarithmic in the register width.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def fill (A : Type) [Reg A] (b : Bool) : A := Reg.enc.symm fun _ => b

@[simp] theorem at_fill (A : Type) [Reg A] (b : Bool) (i : Pos A) :
    atBit (fill A b) i = b := by simp [fill,atBit]

theorem fill_cost (A : Type) [Fintype A] [DecidableEq A] [Reg A] :
    Computes (fill A) (46*(width A+1)) (27*(Nat.clog 2 (width A)+1)) :=
  ((Switch.fanout (width A)).output (turn_layout (Assembly.pos A) Bool).symm).output
    (bits_layout A).symm

def mux (z : Bool × A × A) : A := if z.1 then z.2.1 else z.2.2

def Mux (c : ℕ) : Prop :=
  ∀ (A : Type) [Fintype A] [DecidableEq A] [Reg A],
    Computes (mux (A:=A)) (c*(width A+1)) (c*(Nat.clog 2 (width A)+1))

theorem mux_cost : ∃ c : ℕ, Mux c := by
  obtain ⟨c,hc⟩ := Local.of_fun (mux (A:=Bool))
  refine ⟨c+70,fun A _ _ _ => ?_⟩
  let I := Pos A
  have hc' := (fill_cost A).tensor (Computes.copy (A × A))
  have hl := ((bits_layout A).prod (((bits_layout A).prod (bits_layout A)).trans
    (split_layout I Bool Bool).symm)).trans (split_layout I Bool (Bool × Bool)).symm
  have hs := ((hc'.output hl).seq (hc.rows I)).output (bits_layout A).symm
  apply (hs.mono ?_ ?_).change
  · rintro ⟨b,x,y⟩
    apply bit_ext
    intro i
    change atBit (Reg.enc.symm (fun j => mux (atBit (fill A b) j,atBit x j,atBit y j))) i =
      atBit (mux (b,x,y)) i
    simp only [atBit,Equiv.apply_symm_apply,fill]
    cases b <;> rfl
  · rw [width_prod]
    change _ + width A * c ≤ _
    ring_nf
    omega
  · rw [max_eq_left (by omega)]
    ring_nf
    omega

def keep (z : Bool × A) : A := if z.1 then z.2 else zeros A

theorem keep_cost (hc : Mux c) (A : Type) [Fintype A] [DecidableEq A] [Reg A] :
    Computes (keep (A:=A)) ((c+20)*(width A+1)) ((c+20)*(Nat.clog 2 (width A)+1)) := by
  have p := (Computes.copy A).fork (Computes.zero A A)
  have h := ((Computes.copy Bool).tensor p).seq (hc A)
  exact h.mono (by simp only [width_bool]; ring_nf; omega) (by ring_nf; omega)

end HexagonV2.Lookup
