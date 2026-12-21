import UnitaryQFT.Recenter.Inputs

/-! Generating the three inverse-power tables together. There
is just one high-precision argument t, shared by μ, γ and its
complex conjugate. No power of a long approximation is tabulated. -/
namespace UnitaryQFT.Preprocessing.Calibration.Recenter
open LinearQFT Exact Finset
open Exact.Run

variable {s n d m k p v : ℕ}

open Fast

structure Output (s : ℕ) where
  localPhase : Local s
  layer : Fourier.Plan s
  argument : Gaussian
  mean : Block
  forward : Block
  backward : Block

def generate (C j p : ℕ) (L : Lists (side C p)) : Charged (Output (side C p)) :=
  let r := tables C j p L
  let u := r.out.1
  let w := r.out.2
  let h := long (side C p) p
  let x := build u.coeff u.scale p
  let y := build w.poly w.exp p
  let z := build (reflect w.poly) w.exp p
  ⟨⟨u,w,h.out,x.out,y.out,z.out⟩, r.cost+x.cost+y.cost+z.cost+h.cost⟩

structure Verified (C j p : ℕ) (L : Lists (side C p)) (r : Output (side C p)) : Prop where
  base : Correct C j p L
  original : (r.localPhase,r.layer) = (tables C j p L).out
  mean : Implements r.mean r.argument r.localPhase.coeff r.localPhase.scale p
  forward : Implements r.forward r.argument r.layer.poly r.layer.exp p
  backward : Implements r.backward r.argument (reflect r.layer.poly) r.layer.exp p

theorem from_lists (C : ℕ) :
    ∃ j K N : ℕ, ∀ {p : ℕ}, N ≤ p → ∀ L : Lists (side C p), L.Valid C →
      (generate C j p L).cost ≤ K*quasi 18 (2^p) ∧ Verified C j p L (generate C j p L).out := by
  obtain ⟨j,A,hA⟩ := table_generation C
  obtain ⟨B,M,hB⟩ := inputs (rate C j+2)
  obtain ⟨D,N,hD⟩ := inputs (3*(C+4100))
  obtain ⟨E,hE⟩ := long_cost
  refine ⟨j,A+B+D+D+E,16*divisor (Seed.exponent C)+M+N,?_⟩
  intro p hp L hL
  have hh : 16*divisor (Seed.exponent C) ≤ p+1 := by omega
  have hs : 2 ≤ side C p := (by decide : 2 ≤ 16).trans (subword_min hh)
  obtain ⟨ht,hc⟩ := hA hh L hL
  obtain ⟨hx,hx'⟩ := hB hs (by omega : M ≤ p) hc.mean
  obtain ⟨hy,hy'⟩ := hD hs (by omega : N ≤ p) hc.forward
  obtain ⟨hz,hz'⟩ := hD hs (by omega : N ≤ p) hc.backward
  have hh' := order hc.mean
  have hl := hE (by omega : side C p ≤ p)
  refine ⟨?_,hc,rfl,hx',hy',hz'⟩
  refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ht hx) hy) hz) hl).trans ?_
  have hw : 2^p ≤ time p 18 := by simpa [time] using raise p (by decide : 0 ≤ 18)
  rw [←add_mul,←add_mul,←add_mul]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_left _ hw) _).trans ?_
  rw [←add_mul]
  exact Nat.mul_le_mul_left _ (quasi_at ..)

theorem available :
    ∃ C j K N : ℕ, ∀ {p : ℕ}, N ≤ p → ∃ L : Lists (side C p), L.Valid C ∧
      (generate C j p L).cost ≤ K*quasi 18 (2^p) ∧ Verified C j p L (generate C j p L).out := by
  obtain ⟨C,M,hM⟩ := lists_exist
  obtain ⟨j,K,N,hN⟩ := from_lists C
  refine ⟨C,j,K,M+N,fun {p} hp => ?_⟩
  obtain ⟨L,hL⟩ := (hM (by omega : M ≤ p)).2
  exact ⟨L,hL,hN (by omega) L hL⟩

end UnitaryQFT.Preprocessing.Calibration.Recenter
