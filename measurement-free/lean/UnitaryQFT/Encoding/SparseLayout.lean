import UnitaryQFT.Encoding.SparseTerms

/-! Consecutive groups of the concatenation of the four indicator
vectors. The last group is padded with zeros by packPanel. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

def length (J R K : Type) [Fintype J] [Fintype R] [Fintype K] :=
  Fintype.card J + (Fintype.card R + (Fintype.card K + Fintype.card K))

def ceilGroups (M k : ℕ) := (M+k-1)/k

theorem ceilGroups_ge (M : ℕ) {k : ℕ} (hk : 0 < k) : M ≤ ceilGroups M k * k := by
  rw [Nat.mul_comm]
  have h := Nat.div_add_mod (M+k-1) k
  have hh := Nat.mod_lt (M+k-1) hk
  unfold ceilGroups
  omega

def layout (J R K : Type) [Fintype J] [Fintype R] [Fintype K] {k : ℕ} (hk : 0 < k) :
    Cell J R K ↪ Fin (ceilGroups (length J R K) k) × Fin k :=
  let p := ((Fintype.equivFin K).sumCongr (Fintype.equivFin K)).trans finSumFinEquiv
  let q := ((Fintype.equivFin R).sumCongr p).trans finSumFinEquiv
  let r := ((Fintype.equivFin J).sumCongr q).trans finSumFinEquiv
  (r.toEmbedding.trans (Fin.castLEEmb (ceilGroups_ge (length J R K) hk))).trans
    finProdFinEquiv.symm.toEmbedding

variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {a n k m s t : ℕ}

def TermDraw (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ) (rows : Finset J → Finset R)
    (u : Seed a n k m) : Option (Option (Term a J R K)) :=
  let valid := (terms a s t rows K).map (encode a e)
  let h := encodeValue (a := a) e (fun x => (rows x.2.1).card) 0
  (draw valid h u).map (fun b => b.bind (encodeValue e some none))

theorem term_sum (e : Cell J R K ↪ Fin n × Fin k)
    (rows : Finset J → Finset R) (V : Option (Term a J R K) → ℂ)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) (s : ℕ) :
    (∑ u : Seed a n k m, value V (TermDraw e s t rows u)) =
      (2:ℂ)^budget a n k m * ((3/4:ℂ) *
        (V none + ∑ x ∈ terms a s t rows K, V (some x) / 2^(rows x.2.1).card)) := by
  let valid := (terms a s t rows K).map (encode a e)
  let h := encodeValue (a := a) e (fun x => (rows x.2.1).card) 0
  let W := fun z : Option (Key a n k) => z.elim (V none) (encodeValue e (fun x => V (some x)) 0)
  have he (u : Seed a n k m) :
      value V (TermDraw e s t rows u) = value W (draw valid h u) := by
    change value V ((draw valid h u).map (fun b => b.bind (encodeValue e some none))) = _
    cases hd : draw valid h u with
    | none => rfl
    | some z =>
      cases z with
      | none => rfl
      | some x =>
        obtain ⟨y,_,rfl⟩ := mem_map.mp (draw_valid _ _ _ hd)
        simp [value,W,encode_eq]
  simp_rw [he]
  have ht := terms_mean e rows (fun x => V (some x)) (V none) hs s
  dsimp only at ht
  rw [seed_card] at ht
  push_cast at ht
  exact (div_eq_iff (by exact pow_ne_zero _ (by norm_num) : (2:ℂ)^budget a n k m ≠ 0)).mp ht |>.trans (mul_comm _ _)

end UnitaryQFT.Encoding.Sparse
