import UnitaryQFT.Decoder.GridGroups
import UnitaryQFT.Decoder.Reassign
import UnitaryQFT.Synthesis.PhysicalErase

/-! The two passes give linear-size circuits at every required
group size. The only circuit estimate still needed for the linear
QFT bound on this route is the product phase. -/
noncomputable section
namespace UnitaryQFT
open LinearQFT LinearQFT.Circuit Finset Subword Seed Readout Readout.Lift Dyadic
open Voting Voting.Grid
open Encoding (Computes write)

theorem Readout.groups : ∃ b, LinearGroups b :=
  ⟨_,Grid.linearGroups (K:=79000000) (fun D hp hg hs => reconstruction D hp hg hs)⟩

theorem Readout.linear_physical :
    ∃ C : ℕ, ∀ p : ℕ, threshold ≤ p → PhysicalErase (wordWidth p) (pairIndex p+1) (C*2^p) := by
  obtain ⟨b,hb⟩ := Readout.groups
  exact ⟨_,fun p hp => physical (linear_erasure hb p hp)⟩

theorem circuit_bounds_of_product {g : ℕ} (h : ProductPhaseBound g) : CircuitBounds := by
  obtain ⟨b,hb⟩ := Readout.groups
  exact circuit_bounds_of_groups h hb

theorem circuit_bounds_of_cyclic {a g : ℕ}
    (h : ∀ n l : ℕ, a*(l+1) ≤ n → 1 ≤ n → Nonempty (Product.Trial n l (g*n))) :
    CircuitBounds :=
  circuit_bounds_of_product (Product.cyclic_suffices h)

theorem Voting.physical_linear :
    ∃ C : ℕ, ∀ k : ℕ, 2 ≤ k → 20 ≤ Nat.clog 2 (Nat.clog 2 k) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (a : Fin k ↪ I)
      (enc : Bits k → I → Bool) (dec : (I → Bool) → Bits k),
      Fintype.card I ≤ 4*k ∧
      Alphabet (move (write enc)) (14616*k) (1624*k) ∧
      Alphabet (move (write dec)) (C*k) (C*k) ∧
      (∀ x i, enc x (a i) = x i) ∧
      (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
      ∀ P : I → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  obtain ⟨b,hb⟩ := Readout.groups
  refine ⟨9*(1+(4*b+10000)),?_⟩
  intro k hk ht
  obtain ⟨t,l,ht',hkt,hl,hsize⟩ := sizes hk ht
  obtain ⟨J,R,fj,dj,fr,dr,hj,hr,H,hH,hD⟩ := hb k t ht' (by omega) hkt
  rw [← hj] at hsize
  obtain ⟨Y,fy,dy,hY,C,hC,hc⟩ := recursive_code H hH.1 (by rw [hj]; positivity) hr
    (by omega) hl hsize k (Fin k) (Fintype.card_fin _)
  have hy : Fintype.card Y ≤ 4*k := by omega
  obtain ⟨e,d,rfl,rfl,he,hd,hf⟩ := C.common hk hy
  have ha := hC.mono (show _ ≤ 1620*k by omega)
  have hh := (hc b hD).mono (show _ ≤ (4*b+10000)*k by
    apply le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hy) _)
    ring_nf
    exact le_rfl)
  refine ⟨Y,fy,dy,C.data,_,_,hy,(write_cost ha).mono (by omega) (by omega),
    (write_cost hh).mono ?_ ?_,he,hd,hf⟩
  · rw [Fintype.card_fin,Nat.mul_assoc 9,add_mul 1,one_mul]
  · rw [Fintype.card_fin,Nat.mul_assoc 9,add_mul 1,one_mul]
    omega

end UnitaryQFT
