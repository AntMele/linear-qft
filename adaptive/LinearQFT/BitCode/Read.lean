import LinearQFT.BitCode.Address

/-! The program reads the field selecting the walk, leaving a clock of exactly two bits per coordinate position. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Lookup
open Expanders Block

def read (r : ℕ) : Block Unit (Tag r) :=
  (((takeBits .edge 10 Unit).seq (takeBits .vertex (96*r) _)).adapt id
    (unpack r)).seq (discard .size (96*r))

def setupCost (r : ℕ) := 11+(96*r+1)+(96*r+1)

theorem read_all {p r : ℕ} (z : Column p r) (a : Expanders.Port) :
    (read r).Runs ()
      (arguments p (count p r) (leftIndex p r z).val (portIndex a).val)
      (z.2,a) (deck (encode p) (Stream.clock p) (rest (96*r) (leftIndex p r z).val)
        (rest 10 (portIndex a).val) [] [] []) (setupCost r) := by
  let i := encode p
  let h := encode (count p r)
  let v := encode (leftIndex p r z).val
  let k := encode (portIndex a).val
  let k' := rest 10 (portIndex a).val
  let v' := rest (96*r) (leftIndex p r z).val
  let u : Unit × Fin (2^10) :=
    ((),⟨(portIndex a).val % 2^10,Nat.mod_lt _ (by decide)⟩)
  let t : Fin (2^(96*r)) :=
    ⟨(leftIndex p r z).val % 2^(96*r),Nat.mod_lt _ (by positivity)⟩
  have he : (takeBits .edge 10 Unit).Runs () (deck i h v k [] [] []) u
      (deck i h v k' [] [] []) 11 := by
    simpa [k,u] using take_run (t := .edge) (by decide) 10 ()
      (s := deck i h v k [] [] []) rfl
  have hv : (takeBits .vertex (96*r) _).Runs u (deck i h v k' [] [] []) (u,t)
      (deck i h v' k' [] [] []) (96*r+1) := by
    simpa [v,t] using take_run (t := .vertex) (by decide) (96*r) u
      (s := deck i h v k' [] [] []) rfl
  have hs : h.drop (96*r) = Stream.clock p := by
    rw [show h = zeros (96*r) ++ Stream.clock p by
      simp [h,count_power,encode_two,Stream.clock,zeros_add]]
    simpa only [zeros_len] using @List.drop_left Bool (zeros (96*r)) (Stream.clock p)
  have hc : (discard .size (96*r)).Runs (z.2,a) (deck i h v' k' [] [] []) (z.2,a)
      (deck i (Stream.clock p) v' k' [] [] []) (96*r+1) := by
    simpa [hs] using discard_run (t := .size) (by decide) (96*r) (z.2,a)
      (s := deck i h v' k' [] [] []) rfl
  rw [init]
  exact (((he.seq hv).adapt id (unpack r) () rfl).change (fields z a) rfl).seq hc

end Lookup

end LinearQFT.BitCode
