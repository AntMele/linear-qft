import UnitaryQFT.Encoding.SparseProjection

/-! All projection levels use the same s-bit words. Only the leading
j+1 bits are read at level j. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

variable {K : Type} [Fintype K] [DecidableEq K] {k s j : ℕ}

def divideWord (hk : k ≤ s) : Word s ≃ Word k × Word (s-k) :=
  let e := (finCongr (show 2^s = 2^k*2^(s-k) by rw [← pow_add,Nat.add_sub_of_le hk])).trans
    finProdFinEquiv.symm
  (((ZMod.finEquiv _).toEquiv.symm).trans e).trans
    ((ZMod.finEquiv _).toEquiv.prodCongr (ZMod.finEquiv _).toEquiv)

def leading (hk : k ≤ s) (u : V K s) : V K k := fun i => (divideWord hk (u i)).1

theorem leading_mean (hk : k ≤ s) (F : V K k → ℂ) :
    (∑ z, F (leading hk z)) / volume s K = (∑ u, F u) / volume k K := by
  let e : V K s ≃ V K k × V K (s-k) :=
    (Equiv.piCongrRight (fun _ : K => divideWord hk)).trans
      (Equiv.arrowProdEquivProdArrow K (fun _ => Word k) (fun _ => Word (s-k)))
  have he : (∑ z, F (leading hk z)) =
      (volume (s-k) K:ℂ) * ∑ u, F u := by
    change (∑ z, F (e z).1) = _
    rw [Equiv.sum_comp e (fun x => F x.1),Fintype.sum_prod_type]
    simp only [sum_const,card_univ,nsmul_eq_mul,V,Fintype.card_fun,card_word,volume,← mul_sum]
  have hv : volume s K = volume (s-k) K * volume k K := by
    rw [volume,volume,volume,← mul_pow,← pow_add,Nat.sub_add_cancel hk]
  rw [he,hv,Nat.cast_mul]
  have hn : (volume (s-k) K:ℂ) ≠ 0 := by simp [volume]
  field_simp

theorem fixed_word_subtraction (hj : j < s) (t : ℕ) (q : K → ℤ)
    (F : V K (j+1) → ℂ) :
    -(test (j+1) t q F) =
      ∑ S ∈ (univ : Finset K).powerset with S.card ≤ t,
        ∑ I ∈ S.powerset, (∑ u : V K s, signedTerm q S I (leading hj u) *
          F (forceZero I (leading hj u))) / volume s K := by
  rw [subtraction_terms]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro I _
  exact (leading_mean hj (fun z => signedTerm q S I z * F (forceZero I z))).symm

end UnitaryQFT.Encoding.Sparse

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {a k m t q l r : ℕ}
    {X Y B : Type} [Reg X] [Fintype X] [DecidableEq X] [Reg Y] [Fintype Y]
    [DecidableEq Y] [Reg B] [Fintype B] [DecidableEq B]

/-- Using the manuscript's widths and layout, only the cost of the
two selector operations remains to be supplied for Decoded. -/
theorem decoded_terms (hk : 0 < k) (s : ℕ)
    (rows : Finset J → Finset R) (p : Option (Term (Nat.clog 2 s) J R K) → Word q → Bool × Y)
    (F : Y → X → ℂ) :
    let n := ceilGroups (length J R K) k
    let d := selectTerm (layout J R K hk) s t m rows p
    (∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      Nat.clog 2 s+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) →
    Gates 3 (multiplex (fun i => perm (route (X := X) (B := B) (d i)))) l r →
    Gates 3 (multiplex (fun i => onRight ((X × Y) × B) (flag (d i)))) l r →
    Decoded (budget (Nat.clog 2 s) n k m + q) l r B F (signedMean s t rows p F) := by
  intro n d hs ha hb
  exact ⟨d,selector_sum (layout J R K hk) s rows p hs F,ha,hb⟩

end UnitaryQFT.Encoding.Sparse
