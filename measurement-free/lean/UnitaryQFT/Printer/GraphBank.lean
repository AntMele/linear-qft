import UnitaryQFT.Printer.Graph

/-! The neighbor lookup is a bounded run of a finite bit machine. Its step bound fits the price of an indexed read even when the vertex has a short binary representation. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192

open Compact BitPlans
variable {S T U : Frame} {r : T → S} {m n d b k w : S → ℕ}
    {a : ∀ i, Ports (m i) (n i) (d i)}
    {R : S → ℝ} {j : ∀ i, Fin (m i)} {x : ∀ i, Fin (d i)}
open Encoder
variable {N : Compact.Network} {t : Encoder.Reader} {u v : S → ℕ}

open LinearQFT.BitMachine

def graphQuery (t : Encoder.Reader) (x y : ℕ) :=
  let n := x/2
  let l := (Nat.log 2 n-t.start)/2
  let row := (t.table.readResult (arguments l n (y/1024) (y%1024)) (Decoder.polyCost 64 2 n)).1
  row % (n/4)

theorem graphQuery_eq (t : Encoder.Reader) (p : ℕ) (x : Fin (Encoder.width t (p+1)))
    (k : Fin 1024) : graphQuery t (2*Encoder.width t (p+1)) (1024*x.val+k.val) =
      (neighbor t p x k).val := by
  have a : (2*Encoder.width t (p+1))/2 = Encoder.width t (p+1) := by omega
  have b : (Nat.log 2 (Encoder.width t (p+1))-t.start)/2 = p+1 := by
    rw [Encoder.width,Nat.log_pow (by decide : 1 < 2)]
    omega
  have c : Encoder.width t (p+1)/4 = Encoder.width t p := by rw [width_step];omega
  have d : (1024*x.val+k.val)/1024 = x.val := by omega
  have e : (1024*x.val+k.val)%1024 = k.val := by omega
  simp only [graphQuery,a,b,c,d,e,neighbor]

theorem graphQuery_cost (x y z : ℕ) : Decoder.polyCost 64 2 (x/2) ≤ 64*price x y z := by
  have step : LinearQFT.bits (x/2+2) ≤ x.size+2 := by
    have hc : x/2 < 2^x.size := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.size_le.mp le_rfl)
    apply bits_le (by omega)
    rw [pow_add]
    norm_num
    omega
  exact Nat.mul_le_mul_left 64 ((Nat.pow_le_pow_left (step.trans
    (by omega : x.size+2 ≤ x.size+y.size+z.size+2)) 2).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)))

def withGraph (t : Encoder.Reader) (b : Bank) : Bank := fun x y =>
  if x%2 = 0 then graphQuery t x y else b (x/2) y

theorem withGraph_ok (S : Frame) (t : Encoder.Reader) (b : S → Bank)
    (h : ∀ i, S.bank i = withGraph t (b i)) : HasGraph S t := by
  intro i p x k
  rw [h,withGraph,if_pos (by omega)]
  exact graphQuery_eq ..

end UnitaryQFT.Preprocessing.Wired.Printer
