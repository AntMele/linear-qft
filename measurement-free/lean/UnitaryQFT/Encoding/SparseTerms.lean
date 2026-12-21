import UnitaryQFT.Encoding.SparseAverage
import UnitaryQFT.Encoding.SparseBound

/-! The four indicator strings of Appendix J. The embedding into the
panel assigns one cell to each bit, leaving the remaining cells zero. -/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch

abbrev Cell (J R K : Type) := J ⊕ R ⊕ K ⊕ K
abbrev Term (a : ℕ) (J R K : Type) :=
  Fin (2^a) × Finset J × Finset R × Finset K × Finset K

variable {J R K : Type} [Fintype J] [Fintype R] [Fintype K]
    [DecidableEq J] [DecidableEq R] [DecidableEq K] {a n k m s t : ℕ}

def indicators (x : Term a J R K) : Finset (Cell J R K) :=
  x.2.1.disjSum (x.2.2.1.disjSum (x.2.2.2.1.disjSum x.2.2.2.2))

def terms (a s t : ℕ) (rows : Finset J → Finset R) (K : Type) [Fintype K] [DecidableEq K] :=
  univ.filter (fun x : Term a J R K =>
    x.1.val < s ∧ x.2.1 ≠ ∅ ∧ x.2.1.card ≤ t ∧ x.2.2.1 ⊆ rows x.2.1 ∧
    x.2.2.1.card ≤ t ∧ x.2.2.2.1.card ≤ t ∧ x.2.2.2.2 ⊆ x.2.2.2.1)

def encode (a : ℕ) (e : Cell J R K ↪ Fin n × Fin k) : Term a J R K ↪ Key a n k where
  toFun x := (x.1,packPanel e (indicators x))
  inj' := by
    rintro ⟨i,S,P,U,V⟩ ⟨j,T,Q,W,Z⟩ h
    obtain ⟨rfl,hp⟩ := Prod.mk.inj h
    have hh := packPanel_injective e hp
    simpa [indicators] using hh

def encodeValue {T : Type} (e : Cell J R K ↪ Fin n × Fin k) (v : Term a J R K → T)
    (defaultValue : T) : Key a n k → T :=
  Function.extend (encode a e) v (fun _ => defaultValue)

omit [Fintype J] [Fintype K] [Fintype R] in
theorem encode_eq {T : Type} (e : Cell J R K ↪ Fin n × Fin k) (v : Term a J R K → T)
    (defaultValue : T) (x : Term a J R K) :
    encodeValue e v defaultValue (encode a e x) = v x :=
  (encode a e).injective.extend_apply _ _ _

theorem encoded_width (e : Cell J R K ↪ Fin n × Fin k)
    {rows : Finset J → Finset R} {x : Term a J R K} (hx : x ∈ terms a s t rows K) :
    weight (encode a e x) ≤ a + n + 4*k*t := by
  obtain ⟨_,_,_,hS,_,hP,hU,hV⟩ := mem_filter.mp hx
  have hc : (indicators x).card ≤ 4*t := by
    simp only [indicators,card_disjSum]
    have := card_le_card hV
    omega
  have hd := Nat.mul_le_mul_left k ((packPanel_active e _).trans hc)
  change a + n + k * active (packPanel e (indicators x)) ≤ _
  nlinarith

/-- All valid choices of j, the mask, the prescribed pivot bits, the
tolerant set and the identity positions have the required weight.
Choices outside the image, including nonzero padding, are rejected. -/
theorem terms_mean (e : Cell J R K ↪ Fin n × Fin k)
    (rows : Finset J → Finset R) (V : Term a J R K → ℂ) (v : ℂ)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) (s : ℕ) :
    let valid := (terms a s t rows K).map (encode a e)
    let h := encodeValue (a := a) e (fun x => (rows x.2.1).card) 0
    let W := fun z : Option (Key a n k) => z.elim v (encodeValue e V 0)
    (∑ u : Seed a n k m, value W (draw valid h u)) / Fintype.card (Seed a n k m) =
      (3/4:ℂ) * (v + ∑ x ∈ terms a s t rows K, V x / 2^(rows x.2.1).card) := by
  intro valid h W
  have hw (x : Key a n k) (hx : x ∈ valid) : weight x + 2 ≤ h x ∧ h x ≤ m := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
    obtain ⟨_,_,hS,ht,_⟩ := mem_filter.mp hz
    obtain ⟨ha,hb⟩ := hs _ hS ht
    unfold h
    rw [encode_eq]
    exact ⟨(Nat.add_le_add_right (encoded_width e hz) 2).trans ha,hb⟩
  rw [sparse_mean valid h hw]
  simp [valid,h,W,sum_map,encode_eq]

end UnitaryQFT.Encoding.Sparse
