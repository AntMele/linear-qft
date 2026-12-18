import LinearQFT.BitCode.Neighbor
import LinearQFT.BitCode.Dimensions

/-! Both classical programs have a common quadratic bound in the input bit length. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

open Expanders Decoder

theorem steps_le (p r : ℕ) :
    Lookup.steps r p ≤ polyCost 64 2 (count p r) := by
  have hb : 96*r+p*2+1 ≤ bits (2^(96*r+p*2)+2) := by
    rw [← bits_two]; exact bits_mono (by omega)
  rw [count_power]
  calc
    _ ≤ 64*(96*r+p*2+1) := by
      unfold Lookup.steps Lookup.setupCost Lookup.fillCost
      omega
    _ ≤ 64*(96*r+p*2+1)^2 := by gcongr; nlinarith
    _ ≤ _ := by unfold polyCost; gcongr

theorem asked (K : Seed) (p : ℕ) (v : Fin (count p K.r))
    (k : Fin ((K.graph p).col v).card) :
    ((Lookup.program K).machine ()).Returns (arguments p (count p K.r) v k)
      ((((K.graph p).col v).orderEmbOfFin rfl k).val) 0 (polyCost 64 2 (count p K.r)) := by
  rw [K.entry]
  let z := (leftIndex p K.r).symm v
  let a := portIndex.symm (Fin.cast (K.regular p v) k)
  obtain ⟨j,hj,h⟩ := Lookup.query K z a
  refine ⟨j,hj.trans (steps_le p K.r),?_⟩
  rw [show leftIndex p K.r z = v from Equiv.apply_symm_apply _ _,
    show portIndex a = Fin.cast (K.regular p v) k from Equiv.apply_symm_apply _ _] at h
  simpa only [Fin.coe_cast, Seed.address, z, a] using h

def explicit (K : Seed) : Explicit K.family where
  dimensions := (Counter.dims (96*K.r)).machine ()
  neighbor := (Lookup.program K).machine ()
  C := 64
  degree := 2
  dims p := by
    obtain ⟨j,hj,h⟩ := Counter.correct K p
    exact ⟨j,hj.trans (Nat.mul_le_mul_right _ (by decide : 16 ≤ 64)),h⟩
  column := asked K

/-- All graph and uniformity properties required of the decoder, with no external input. -/
theorem construction : ∃ A : Family, Nonempty (Explicit A) := by
  obtain ⟨K⟩ := seed_exists
  exact ⟨K.family,⟨explicit K⟩⟩

end LinearQFT.BitCode
