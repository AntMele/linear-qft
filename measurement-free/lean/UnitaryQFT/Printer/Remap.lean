import UnitaryQFT.Printer.Gates

/-! Both relocation and inversion scan the input gate list once. Inversion also reverses the order and replaces each T gate by seven T gates. -/
namespace UnitaryQFT.Preprocessing.Wired.Printer
open Exact.Run

open LinearQFT LinearQFT.Circuit Listing
open Preprocessing.Assembly
set_option synthInstance.maxSize 8192


variable {S T U : Frame} {x y z a b n m k g h : S → ℕ} {d e : ℕ}
variable {gs : ∀ i, List (Gate (n i))} {r : T → S} {j : ∀ i, Gate (n i)}

theorem Lists.replicate {A : S → Type} [∀ i, Key (A i)] {u : ∀ i, A i}
    (a : Fast S u) (k : ℕ) : Lists S (fun _ => k) (fun i => List.replicate k (u i)) := by
  induction k with
  | zero => exact Lists.empty S A
  | succ k ih =>
    convert (Lists.single a).append ih using 1
    · funext i
      omega

theorem Lists.relocate (a : Lists S g gs) {e : ∀ i, Fin (n i) ↪ Fin (m i)}
    (b : Map S (fun i => ⇑(e i))) :
    Lists S g (fun i => (gs i).map (Gate.relocate (e i))) := by
  have h : Lists S (fun i => g i*1)
      (fun i => (gs i).flatMap (fun x => [Gate.relocate (e i) x])) := by
    refine a.flatMap (FastNat.const S 1) ?_
    intro T r t z hz
    apply Lists.readGate hz
    · intro U q k x hx he
      simp only [he,Gate.relocate]
      exact Lists.single (b.on (t.comp k) hx).hadamard
    · intro U q k x hx he
      simp only [he,Gate.relocate]
      exact Lists.single (b.on (t.comp k) hx).phase
    · intro U q k x y hx hy hd he
      simp only [he,Gate.relocate]
      exact Lists.single ((b.on (t.comp k) hx).cnot (b.on (t.comp k) hy) _)
  simpa only [flatMap_one,mul_one] using h

theorem Lists.inverse (a : Fast S j) :
    Lists S (fun _ => 7) (fun i => Binary.inverse (j i)) := by
  apply Lists.readGate a
  · intro T r t x hx he
    simp only [he,Binary.inverse]
    exact (Lists.single hx.hadamard).mono (by simp)
  · intro T r t x hx he
    simp only [he,Binary.inverse]
    exact Lists.replicate hx.phase 7
  · intro T r t x y hx hy hd he
    simp only [he,Binary.inverse]
    exact (Lists.single (hx.cnot hy hd)).mono (by simp)

theorem Lists.backwards (a : Lists S g gs) :
    Lists S (fun i => 7*g i) (fun i => Binary.backwards (gs i)) := by
  exact (a.reverse.flatMap (F:=fun _ => Binary.inverse) (FastNat.const S 7)
    (fun _ _ h => Lists.inverse h)).mono fun i => (Nat.mul_comm ..).le

theorem move_twice {k m n : ℕ} (a : Fin k ↪ Fin m) (b : Fin m ↪ Fin n)
    (l : List (Gate k)) :
    (l.map (Gate.relocate a)).map (Gate.relocate b) = l.map (Gate.relocate (a.trans b)) := by
  rw [List.map_map]
  apply List.map_congr_left
  rintro (_|_|_) _ <;> rfl

theorem move_backwards {m n : ℕ} (e : Fin n ↪ Fin m) (l : List (Gate n)) :
    (Binary.backwards l).map (Gate.relocate e) =
      Binary.backwards (l.map (Gate.relocate e)) := by
  rw [Binary.backwards,Binary.backwards,List.map_flatMap,←List.map_reverse,List.flatMap_map]
  congr 1
  funext j
  cases j <;> rfl

end UnitaryQFT.Preprocessing.Wired.Printer
