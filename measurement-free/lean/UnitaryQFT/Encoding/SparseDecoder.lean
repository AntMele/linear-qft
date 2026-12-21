import UnitaryQFT.Encoding.SparseLayout

/-! A physical signed average of the terms of Appendix J. The
additional independent random bits can be used for the word shifts
and the unprescribed bits of the skew matrix. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {a n k m s t q : ℕ}
    {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
    [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B]

def splitSeed (a n k m q : ℕ) :
    Word (budget a n k m + q) ≃ Seed a n k m × Word q :=
  Fintype.equivOfCardEq (by rw [Fintype.card_prod,seed_card,card_word,card_word,pow_add])

def selectTerm (e : Cell J R K ↪ Fin n × Fin k) (s t m : ℕ) (rows : Finset J → Finset R)
    (p : Option (Term a J R K) → Word q → Bool × Y) (i : Word (budget a n k m + q)) :=
  let u := splitSeed a n k m q i
  (TermDraw e s t rows u.1).map (fun b => p b u.2)

def signedMean (s t : ℕ) (rows : Finset J → Finset R)
    (p : Option (Term a J R K) → Word q → Bool × Y) (F : Y → X → ℂ) (x : X) :=
  let V := fun b : Option (Term a J R K) =>
    (∑ z, sign (p b z).1 * F (p b z).2 x) / (2:ℂ)^q
  (3/4:ℂ) * (V none + ∑ b ∈ terms a s t rows K, V (some b) / 2^(rows b.2.1).card)

omit [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y] [DecidableEq Y] in
theorem selector_sum (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (F : Y → X → ℂ) (x : X) :
    (∑ i, lookup F (selectTerm e s t m rows p i) x) =
      (2:ℂ)^(budget a n k m + q) * signedMean s t rows p F x := by
  let V := fun (z : Word q) (b : Option (Term a J R K)) => sign (p b z).1 * F (p b z).2 x
  let f := fun u : Seed a n k m × Word q => value (V u.2) (TermDraw e s t rows u.1)
  have he (i : Word (budget a n k m + q)) :
      lookup F (selectTerm e s t m rows p i) x = f (splitSeed a n k m q i) := by
    unfold f selectTerm
    dsimp only
    cases TermDraw e s t rows (splitSeed a n k m q i).1 <;> rfl
  simp_rw [he]
  rw [Equiv.sum_comp _ f,Fintype.sum_prod_type,sum_comm]
  unfold f
  simp_rw [term_sum e rows _ hs s]
  rw [← mul_sum, ← mul_sum,sum_add_distrib,sum_comm (s := univ) (t := terms a s t rows K)]
  unfold signedMean
  dsimp only
  simp only [← sum_div, V]
  have hdiv (b : Term a J R K) :
      ((∑ z, sign (p (some b) z).1 * F (p (some b) z).2 x) / (2:ℂ)^q) /
          2^(rows b.2.1).card =
      ((∑ z, sign (p (some b) z).1 * F (p (some b) z).2 x) / 2^(rows b.2.1).card) /
          2^q := by ring
  simp_rw [hdiv, ← sum_div, ← add_div]
  rw [pow_add]
  field_simp

/-- An explicit finite circuit. The cost uses the universal table
implementation of the selector and does not establish a linear bound. -/
theorem signed_circuit (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term a J R K) → Word q → Bool × Y)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    {F : Y → X → ℂ} {U : Sq ((X × Y) × B)} {z : B} {g v : ℕ}
    (hu : zeroBlock (init (X × Y) z) U = diagonal (fun y => F y.2 y.1))
    (hg : Gates 3 U g v) :
    let b := budget a n k m + q
    ∃ W, Gates 3 W (3*listCost b (width Y)+2*b+g) (max b v) ∧
      zeroBlock (entrance X Y z b) W = diagonal (signedMean s t rows p F) := by
  let d := selectTerm e s t m rows p
  have ha := word_table (fun i => route_gates (X := X) (B := B) (d i))
  have hb := word_table (fun i => (flag_gates (d i)).right ((X × Y) × B))
  exact decoded_realize hu hg
    ⟨d,selector_sum e s rows p hs F,ha.mono (le_max_left _ _) (by omega),
      hb.mono (le_max_right _ _) (by omega)⟩

end UnitaryQFT.Encoding.Sparse
