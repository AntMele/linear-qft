import UnitaryQFT.Product.ModularAddress
import UnitaryQFT.Product.SampleTrial

/-! Supply the arithmetic circuit of the sampled trial, including
the tests on the random words and all inverse computations. The
variable degree of the sampled networks costs a logarithmic power. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Sample
open Finset Matrix LinearQFT LinearQFT.Circuit Encoding Shifts Modular
open scoped Classical
variable {m p a j u v h d l s L B c b r : ℕ} [NeZero p]

def multiplier (n : ℕ) :=
  let c := Fintype.card (coordinate n)
  (33 + 2 * Modular.factor (scale n ^12) c)*c

theorem multiplier_bound (n : ℕ) :
    multiplier n ≤ 10^15 * (2^80 * digits n)^11 := by
  have hs : 1 ≤ scale n := (show 1 ≤ 1048576 by decide).trans (scale_min n)
  have he (i : ℕ) (h : i ≤ 44) := Nat.pow_le_pow_right hs h
  apply le_trans _ (Nat.mul_le_mul_left (10^15) (Nat.pow_le_pow_left (scale_upper n) 11))
  rw [← pow_mul]
  simp only [multiplier,card_coordinate,Modular.factor,level,price,costPerBlock,term,A,N,S]
  have h₁ := he 10 (by decide)
  have h₂ := he 20 (by decide)
  have h₃ := he 22 (by decide)
  have h₄ := he 32 (by decide)
  have h₅ := he 34 (by decide)
  ring_nf
  omega

abbrev Words (p n : ℕ) := W p (Fin (positions n (coordinate (n*p))))

theorem wired_overhead (n p b : ℕ) :
    let C := coordinate (n*p)
    let g := Modular.factor (scale (n*p)^12) (Fintype.card C)*(p*n*Fintype.card C)
    averageCost b (g+5) (2*p*positions n C) (p*columns n C) =
      b+multiplier (n*p)*(n*p)+14 := by
  simp only [averageCost,positions,columns,multiplier]
  ring

/-- All input words are read by wiring. The remaining analytic
hypotheses refer only to the core and the correction. -/
theorem wired_trial (hp : m+1+1 = 2^p) (ha : 0 < a)
    (ht : u+v ≤ capacity (span a j*p) j)
    (hj : 4*columns (span a j) (coordinate (span a j*p)) ≤ 2^p)
    (hh : 0 < h) (hd : 4*span a j*p*(Fintype.card (coordinate (span a j*p)) * 2) ≤ d*h)
    {x y : Shift s → Grid (m+1) (Fin (span a j) × (coordinate (span a j*p)))}
    (hx : Wired p x) (hy : Wired p y)
    (R : Labels (m+1) p (span a j) →
         Labels (m+1) p (span a j) → ℂ)
    (hR : ∀ x y, ‖R x y‖ ≤ 1) (hr : ∀ x y, ‖R x y - 1‖ ≤ 1/4)
    (hS : ∀ y, tail (cut (m+1) p (span a j) u) (fun z => R z y) ≤
        1/(2:ℝ)^(l+3))
    (hT : ∀ x, tail (cut (m+1) p (span a j) v) (R x) ≤
        1/(2:ℝ)^(l+3+depthCost (coordinate (span a j*p)) d h u))
    {U : Sq (Words p (span a j) × Words p (span a j))} (hu : Compiles U b)
    (hcore : ∀ x y, ‖U (enc p x,enc p y) (enc p x,enc p y) - wave x y * R x y‖ ≤
        1/(2:ℝ)^(l+3))
    {Z : Sq (Shift s)} (hz : Compiles Z r)
    (hcor : ∀ z, ‖Z z z * wave (x z) (y z) - χ (z.1*z.2)‖ ≤ 1/(2:ℝ)^(l+3))
    (size : r+(b+multiplier (span a j*p)*(span a j*p)+14) ≤ L) :
    Nonempty (Trial s l L) := by
  obtain ⟨e,w,_,hw,harith⟩ := flat_address hp a j (family (m+1) p (span a j)) hx hy
  refine ⟨sampled_trial hp ha ht hj hh hd x y R hR hr hS hT (Modular.bundle w) e harith
    (hu.view hw.symm) ?_ hz hcor ?_⟩
  · simpa only [submatrix_apply,Modular.bundle,Equiv.symm_apply_apply] using hcore
  · rw [wired_overhead]
    exact size

end UnitaryQFT.Product.Cyclic.Sample

namespace UnitaryQFT.Product.Cyclic.Modular
open LinearQFT LinearQFT.Circuit Encoding
variable {M p r : ℕ}

/-- The output is XORed into an arbitrary target and the workspace
is returned to zero. The first budget counts H, T and CNOT gates. -/
theorem addition_gates (hp : M+1 = 2^p) :
    Alphabet (move (write (fun z : Word p × Word p =>
      encode p (decode M z.1 + decode M z.2)))) (9*(600*p+193)) (600*p+193) := by
  have hc := Alphabet.of_gates (copy_compute (add_cost hp))
  rw [width_word,show p+(599*p+193) = 600*p+193 by omega] at hc
  exact hc

theorem rotation_gates [NeZero p] (hp : M+1 = 2^p) (j : ZMod p) :
    Alphabet (move (write (fun x : Word p => encode p (rot j (decode M x)))))
      (9*(238*p+4)) (238*p+4) := by
  have hc := Alphabet.of_gates (copy_compute (rotation_cost hp j))
  rw [width_word,show p+(237*p+4) = 238*p+4 by omega] at hc
  exact hc

theorem rejection_gates [NeZero M] {I : Type} [Fintype I] [DecidableEq I]
    (hp : M+1 = 2^p) {e : Word r ≃ W p I} (he : Wiring e) :
    let k := 1 + (Fintype.card I*(56*p+56)+5)
    Alphabet (move (write (fun x => (residues M e x).isNone))) (9*k) k := by
  have hw : Projection e := fun i => .inr (he i)
  have hc := Alphabet.of_gates (copy_compute ((good_cost M p I).pre hw).negate)
  rw [width_bool] at hc
  have hh : (fun x => (residues M e x).isNone) = (fun x => !good M (e x)) := by
    funext x
    rw [residues_eq hp]
    cases good M (e x) <;> rfl
  rw [hh]
  exact hc

end UnitaryQFT.Product.Cyclic.Modular

namespace UnitaryQFT.Product.Cyclic.Modular
open LinearQFT LinearQFT.Circuit Encoding Shifts
variable {M p s q : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def pieces (q p : ℕ) (u : I → ℕ) (x : Word s) : W p I :=
  fun i => ↑(part q x.val (u i)).val

theorem pieces_proj (q p : ℕ) (u : I → ℕ) :
    Projection (pieces (s:=s) q p u) := by
  rintro ⟨i,j⟩
  exact ((Projection.widen q p).comp (part_proj q s (u i))) j

omit [Fintype I] [DecidableEq I] in
theorem pieces_val (hq : q ≤ p) (u : I → ℕ) (x : Word s) (i : I) :
    (pieces q p u x i).val = (part q x.val (u i)).val := by
  rw [pieces,ZMod.val_natCast,Nat.mod_eq_of_lt]
  exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) hq)

/-- The chunk arguments of Product.chunks satisfy the wiring
requirement, with repetitions and arbitrary fixed offsets allowed. -/
theorem wired_chunks (hp : M+1 = 2^p) (hq : q ≤ p) (u v t : I → ℕ) :
    Wired p (M:=M) (fun z : Shift s => fun i =>
      ↑(Product.rotate s p (t i) (part q z.1.val (u i)).val)) ∧
    Wired p (M:=M) (fun z : Shift s => fun i => ↑(part q z.2.val (v i)).val) := by
  constructor
  · have hh := Wired.chunk ((pieces_proj (s:=s) q p u).comp
      (Projection.fst (B:=Word s))) hp t s
    simpa only [pieces_val hq] using hh
  · refine ⟨_,(pieces_proj q p v).comp Projection.snd,?_⟩
    intro z
    funext i
    exact congrArg (Nat.cast : ℕ → ZMod M) (pieces_val hq v z.2 i)

end UnitaryQFT.Product.Cyclic.Modular
