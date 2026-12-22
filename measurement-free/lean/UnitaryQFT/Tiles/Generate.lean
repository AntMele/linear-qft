import UnitaryQFT.Tiles.Pad

/-! Generate the product phases in batches of P/q entries. The last batch can end at any position. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Tiles

open BitPlans Drawing Wide Inner
variable {q p l k m n d s r a b i j K H g w : ℕ} {δ ε : ℝ} {A B D I : Type}


open Outer
variable {u : Correction.Settings}

theorem room (hp : 16 ≤ p) (h : m*Dyadic.wordWidth p ≤ k*2^p) :
    m ≤ k*count p := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Dyadic.wordWidth p from by have := word_bound p;omega)
  rwa [mul_assoc, mul_comm (count p), Outer.packed hp]

def generate (f : Wide.Ready u p) (h : m*Dyadic.wordWidth p ≤ k*2^p) :
    Wide.Net (phases (m:=m) (w:=Wide.width p)) (k*Correction.tol (Wide.divisor u) p)
      (k*(Wide.cost u+196)*2^p) := by
  let c := Wide.Net.product (pins m (Wide.width p))
    (v:=fun i : Fin k => fun x => Batch.ideal (extract (count p) i.val x))
    (fun _ _ => by simp [Batch.ideal]) (fun i =>
    Wide.Net.pull (Wide.generate f) (batchPins (count p) (Wide.width p))
      (select _ i.val m _) (read _ _ _ _))
  refine Wide.Net.bound (Wide.Net.same c (fun x => grouped x (room f.width_ok.large h))) le_rfl ?_
  rw [mul_assoc k,add_mul (Wide.cost u)]
  apply Nat.mul_le_mul_left
  change Wide.cost u*2^p + 49*(count p*Wide.width p+count p*Wide.width p) ≤ _
  have he : count p*Wide.width p = 2*2^p := by
    rw [Wide.width,mul_left_comm,mul_comm (count p),Outer.packed f.width_ok.large]
  rw [he]
  omega

theorem packedSlots (hp : 16 ≤ p) (h : m ≤ d*Select.slots p) :
    m*Dyadic.wordWidth p ≤ (2048*d)*2^p := by
  have hw : Dyadic.wordWidth p ≤ 1024*p := by have := (Dyadic.word_range p).2;omega
  calc
    _ ≤ d*Select.slots p*(1024*p) := Nat.mul_le_mul h hw
    _ = (1024*d)*(Select.slots p*p) := by ring
    _ ≤ (1024*d)*(2*2^p) := Nat.mul_le_mul_left _ (Select.slots_space p)
    _ = _ := by ring

end Tiles

end UnitaryQFT.Preprocessing.Wired
