import UnitaryQFT.Product.DyadicSizesBound

/-! Simultaneous dimensions for the fixed-degree test and its address
arithmetic. The chunk length q is a power of two of order log s, and
the number of blocks at the bottom of the tree is of order log p.
All implicit constants are independent of s. -/
namespace UnitaryQFT.Product.Cyclic.Fixed
open Filter
variable {k s p q b : ℕ} {C : Type} [Fintype C]

private theorem column_room (hs : 2 ≤ s) (hp : 8*(Nat.log 2 s+1) ≤ p) :
    2400*s ≤ p*2^p := by
  have ht := Nat.log_pos (by decide : 1 < 2) hs
  calc
    _ ≤ 2^12 * 2^(Nat.log 2 s + 1) := Nat.mul_le_mul (by decide)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
    _ ≤ 2^p := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

/-- The coefficient b can be increased to meet any fixed logarithmic
lower bound on the number of bits in a chunk. -/
theorem eventual_dyadic_sizes (k : ℕ) (hc : 0 < Fintype.card C) (hb : 0 < b) :
    ∀ᶠ s : ℕ in atTop, ∃ p q a j z : ℕ,
      q = 2^widthIndex b s ∧ p = 8*q ∧ p ≤ s ∧
      b*(Nat.log 2 s+1) ≤ q ∧ q ≤ 2*b*(Nat.log 2 s+1) ∧
      Nat.clog 2 p ≤ 2^z ∧ 2^z ≤ 2*Nat.clog 2 p ∧
      a = 2^z * (2^k)^2 ∧ p ≤ 2^(2*a) ∧ 4*a*p < 2^j ∧
      4*columns (span a j) C ≤ 2^p ∧
      9*((s+q-1)/q) ≤ span a j * Fintype.card C ∧
      400*s ≤ bits p a j C ∧ bits p a j C < 800*s := by
  let A := 4*Fintype.card C*(4*(16*b*(2^k)^2)*(16*b))^2
  filter_upwards [quartic A,quartic (16*b),eventually_ge_atTop (2:ℕ)] with s hA hB hs
  let q := 2^widthIndex b s
  let p := 8*q
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨hl,hu⟩ := rounded_width hb s
  have hpl : 8*(Nat.log 2 s + 1) ≤ p :=
    Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ hb).trans hl)
  have hpu : p ≤ 16*b*(Nat.log 2 s + 1) :=
    (Nat.mul_le_mul_left 8 hu).trans_eq (by ring)
  have hps : p ≤ s := hpu.trans ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)).trans hB.le)
  obtain ⟨a,z,he,hm,ha,h₁,h₂⟩ := rounded_base (p := p) (by omega) k
  have hx : 4*Fintype.card C*(4*a*p)^2 < 400*s := by
    refine lt_of_le_of_lt ?_ (hA.trans_le (Nat.le_mul_of_pos_left _ (by decide)))
    calc
      _ ≤ 4*Fintype.card C*(4*((16*b*(Nat.log 2 s+1))*(2^k)^2)*(16*b*(Nat.log 2 s+1)))^2 := by
        have h₃ := ha.trans (Nat.mul_le_mul_right ((2^k)^2) hpu)
        gcongr
      _ = _ := by unfold A; ring
  have hap : 0 < a := by rw [he]; positivity
  have hpp : 0 < p := by omega
  obtain ⟨j,h₃,h₄,h₅,h₆⟩ := dimensions hap hpp hc hx (column_room hs hpl)
  exact ⟨p,q,a,j,z,rfl,rfl,hps,hl,hu,h₁,h₂,he,hm,h₅,h₆,
    enough_pairs (q := q) le_rfl hps hpp h₃,h₃,h₄⟩

theorem eventual_sizes (hk : 1048576 ≤ k) (hc : Fintype.card C = (2*k)^10) :
    ∀ᶠ s : ℕ in atTop, ∃ p q a j z : ℕ, 0 < q ∧ p = 8*q ∧ a = 2^z * (2^k)^2 ∧
      p ≤ 2^(2*a) ∧ 4*a*p < 2^j ∧ 4*columns (span a j) C ≤ 2^p ∧
      9*((s+q-1)/q) ≤ span a j * Fintype.card C ∧
      s ≤ bits p a j C ∧ bits p a j C ≤ 1024*s := by
  have hk' : 0 < k := by omega
  have hc' : 0 < Fintype.card C := by rw [hc]; positivity
  filter_upwards [eventual_dyadic_sizes k hc' (by decide : 0 < 1)] with s h
  obtain ⟨p,q,a,j,z,hq,hp,_,_,_,_,_,ha,hm,hj,hcol,hpair,hlo,hhi⟩ := h
  exact ⟨p,q,a,j,z,by rw [hq]; positivity,hp,ha,hm,hj,hcol,hpair,by omega,by omega⟩

end UnitaryQFT.Product.Cyclic.Fixed
