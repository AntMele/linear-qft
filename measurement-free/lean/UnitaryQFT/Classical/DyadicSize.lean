import UnitaryQFT.Classical.DyadicTable

/-! A common word length that also covers every intermediate integer of
the table update. In particular a sum over a table side costs only s
additional magnitude bits, regardless of the order of summation. -/
namespace UnitaryQFT.Preprocessing.Exact
open LinearQFT Finset

variable {s d b : ℕ} {A : Data s}

structure Fits (A : Data s) (d b : ℕ) : Prop where
  pos : 1 ≤ b
  width : s ≤ b
  den : d ≤ b
  num : ∀ x y, (A x y).Small b

theorem Fits.mono (h : Fits A d b) {c : ℕ} (hc : b ≤ c) : Fits A d c :=
  ⟨h.pos.trans hc,h.width.trans hc,h.den.trans hc,fun x y => (h.num x y).mono hc⟩

/-- All four signed integers can be stored in b+2 bits each. -/
theorem signed_size {x : ℤ} (h : |x| ≤ 2^b) : x.natAbs < 2^(b+1) := by
  have ha : x.natAbs ≤ 2^b := by
    exact_mod_cast (show (x.natAbs : ℤ) ≤ 2^b by rwa [Int.natCast_natAbs])
  rw [pow_succ]
  have : 0 < 2^b := by positivity
  omega

theorem Fits.partial (h : Fits A d b) (x y : Word s) (S : Finset (Word s)) :
    (Coeff.total S (fun t => (A (x+t) y).times (A t y).reflect)).Small (b+b+2+s) := by
  apply Coeff.small_total (fun t => (h.num _ _).times (h.num _ _).reflect)
  simpa [Word,ZMod.card] using S.card_le_univ

theorem Fits.avg (h : Fits A d b) (x y : Word s) :
    (numerator A x y).Small (b+b+2+s) := h.partial x y univ

theorem Fits.square (h : Fits A d b) (x y : Word s) :
    ((numerator A x y).times (numerator A x y).reflect).Small
      ((b+b+2+s)+(b+b+2+s)+2) :=
  (h.avg x y).times (h.avg x y).reflect

theorem Fits.three (h : Fits A d b) :
    (Coeff.three.scale (avgDen s d+avgDen s d)).Small ((b+b+2+s)+(b+b+2+s)+2) := by
  have := h.den
  exact (Coeff.small_three.scale _).mono (by unfold avgDen; omega)

theorem Fits.step (h : Fits A d b) :
    Fits (update A d) (nextDen s d) (32*b) := by
  have h₁ := h.pos
  have h₂ := h.width
  have h₃ := h.den
  refine ⟨by omega,by omega,by unfold nextDen avgDen; omega,?_⟩
  intro x y
  exact ((h.avg x y).times (h.three.add (h.square x y).neg)).mono (by omega)

theorem Fits.iteration (h : Fits A d b) (j : ℕ) :
    Fits (iterate A d j).1 (iterate A d j).2 (32^j*b) := by
  induction j with
  | zero => simpa [iterate,cache_eq] using h
  | succ j ih =>
    rw [iterate,pow_succ', mul_assoc]
    simp only [cache_eq]
    exact ih.step

theorem Fits.all (h : Fits A d b) {u j : ℕ} (hu : u ≤ j) :
    Fits (iterate A d u).1 (iterate A d u).2 (32^j*b) :=
  (h.iteration u).mono (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu))

end UnitaryQFT.Preprocessing.Exact
