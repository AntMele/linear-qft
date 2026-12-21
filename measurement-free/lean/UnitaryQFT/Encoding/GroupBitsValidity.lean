import UnitaryQFT.Encoding.GroupBitsTests

/-!
Weight, support, subset and padding tests of Appendix J. The circuit
reads a supplied indicator array for the occupied rows. Its cost includes
the index range check and all three Hamming-weight checks.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset
set_option synthInstance.maxSize 1024

variable {J R K X : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] [Reg X] {n k a d : ℕ}

private def wt (x : J → Bool) := (univ.filter fun i => x i = true).card

private def included (u v : J → Bool) := decide (∀ i, u i = true → v i = true)

def fieldTest (s t : ℕ) (j : Word a) (l : J → Bool) (p occupied : R → Bool)
    (u v : K → Bool) : Bool :=
  (!decide (s ≤ j.val)) && (!decide (wt l ≤ 0)) && decide (wt l ≤ t) &&
    included p occupied && decide (wt p ≤ t) && decide (wt u ≤ t) && included v u

def testBudget (a d : ℕ) (J R K : Type) [Fintype J] [Fintype R] [Fintype K] :=
  282*a+294 + (Fintype.card J * addBudget d+(282*d+289)+5)*2 + 5 +
  Fintype.card R*112 + (Fintype.card R * addBudget d+(282*d+289)+5) +
  (Fintype.card K * addBudget d+(282*d+289)+5) + Fintype.card K*112 + 6*51

theorem compute_fieldTest (s t : ℕ) {j : X → Word a} {l : X → J → Bool}
    {p occupied : X → R → Bool} {u v : X → K → Bool}
    (hj : Projection j) (hl : Projection l) (hp : Projection p) (ho : Projection occupied)
    (hu : Projection u) (hv : Projection v)
    (hJ : Fintype.card J < 2^d) (hR : Fintype.card R < 2^d)
    (hK : Fintype.card K < 2^d) :
    Computes (fun x => fieldTest s t (j x) (l x) (p x) (occupied x) (u x) (v x))
      (testBudget a d J R K) := by
  have h₁ := ((Computes.threshold a s).pre hj).negate
  have h₂ := h₁.conjunction (Computes.atMost hl 0 hJ).negate
  have h₃ := h₂.conjunction (Computes.atMost hl t hJ)
  have h₄ := h₃.conjunction (Computes.subset hp ho)
  have h₅ := h₄.conjunction (Computes.atMost hp t hR)
  have h₆ := h₅.conjunction (Computes.atMost hu t hK)
  exact (h₆.conjunction (Computes.subset hv hu)).mono (by unfold testBudget; omega)

abbrev CheckData (n k a : ℕ) (R : Type) := Word a × Panel n k × (R → Bool)

def validate (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k) (x : CheckData n k a R) :=
  let b := columns e x.2.1
  paddingOK e x.2.1 && fieldTest s t x.1 (fun i => b (.inl i))
    (fun i => b (.inr (.inl i))) x.2.2 (fun i => b (.inr (.inr (.inl i))))
    (fun i => b (.inr (.inr (.inr i))))

theorem compute_validate (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (hJ : Fintype.card J < 2^d) (hR : Fintype.card R < 2^d)
    (hK : Fintype.card K < 2^d) :
    Computes (validate (a:=a) s t e) (n*k*56+testBudget a d J R K+51) := by
  have hy : Projection (fun x : CheckData n k a R => x.2.1) :=
    Projection.fst.comp Projection.snd
  have hb := (columns_proj e).comp hy
  have hf {B : Type} [Fintype B] [DecidableEq B] (f : B → Cell J R K) :
      Projection (fun x : CheckData n k a R => fun i => columns e x.2.1 (f i)) :=
    fun z => hb (f z.1,z.2)
  exact ((padding_computes e).pre hy).conjunction
    (compute_fieldTest s t Projection.fst (hf Sum.inl) (hf fun i => .inr (.inl i))
      (Projection.snd.comp Projection.snd) (hf fun i => .inr (.inr (.inl i)))
      (hf fun i => .inr (.inr (.inr i))) hJ hR hK)

def indexWord (j : Fin (2^a)) : Word a := (j.val : Word a)

def bitSet (S : Finset J) (i : J) := decide (i ∈ S)

private theorem wt_bits (S : Finset J) : wt (bitSet S) = S.card := by
  have h : univ.filter (fun i => bitSet S i = true) = S := by ext i; simp [bitSet]
  rw [wt,h]

private theorem included_bits (S T : Finset J) :
    included (bitSet S) (bitSet T) = true ↔ S ⊆ T := by
  simp [included,bitSet,Finset.subset_iff]

/-- Every panel in the image is accepted precisely on the finite set of
terms used to evaluate the signed average. -/
theorem validate_encode (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (rows : Finset J → Finset R) (x : Term a J R K) :
    validate s t e (indexWord x.1,(encode a e x).2,bitSet (rows x.2.1)) = true ↔
      x ∈ terms a s t rows K := by
  rcases x with ⟨j,L,P,S,I⟩
  let T := indicators ((j,L,P,S,I) : Term a J R K)
  have hb : columns e (packPanel e T) = bitSet T := by
    funext i; simp [columns,packPanel,bitSet]
  have hp : paddingOK e (packPanel e T) = true := (padding_iff _ _).mpr (by rw [recover_pack])
  have he : bitSet T = Sum.elim (bitSet L) (Sum.elim (bitSet P) (Sum.elim (bitSet S)
      (bitSet I))) := by
    funext i
    rcases i with _|(_|(_|_)) <;> simp [T,bitSet,indicators]
  simp only [validate,encode,Function.Embedding.coeFn_mk]
  rw [hp,hb,he]
  simp [fieldTest,wt_bits,included_bits,indexWord,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt,
    terms,Finset.card_eq_zero,and_assoc]

def readTerm (e : Cell J R K ↪ Fin n × Fin k) (x : Key a n k) : Term a J R K :=
  let v := recover e x.2
  (x.1,univ.filter fun i => Sum.inl i ∈ v,
    univ.filter fun i => Sum.inr (Sum.inl i) ∈ v,
    univ.filter fun i => Sum.inr (Sum.inr (Sum.inl i)) ∈ v,
    univ.filter fun i => Sum.inr (Sum.inr (Sum.inr i)) ∈ v)

theorem read_encoded (e : Cell J R K ↪ Fin n × Fin k) (x : Term a J R K) :
    readTerm e (encode a e x) = x := by
  rcases x with ⟨j,l,p,u,v⟩
  simp [readTerm,encode,recover_pack,indicators]

theorem reencode (e : Cell J R K ↪ Fin n × Fin k) (x : Key a n k)
    (hp : paddingOK e x.2 = true) : encode a e (readTerm e x) = x := by
  have he : indicators (readTerm e x) = recover e x.2 := by
    ext i
    rcases i with _|(_|(_|_)) <;> simp [indicators,readTerm]
  refine Prod.ext rfl ?_
  change packPanel e (indicators _) = _
  rw [he]
  exact (padding_iff _ _).mp hp

theorem validate_iff (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (rows : Finset J → Finset R) (x : Key a n k) :
    validate s t e (indexWord x.1,x.2,bitSet (rows (readTerm e x).2.1)) = true ↔
      x ∈ (terms a s t rows K).map (encode a e) := by
  constructor
  · intro h
    have hp : paddingOK e x.2 = true := (Bool.and_eq_true _ _ |>.mp h).1
    have he := reencode e x hp
    refine mem_map.mpr ⟨readTerm e x,(validate_encode s t e rows _).mp ?_,he⟩
    rw [he]
    exact h
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    rw [read_encoded]
    exact (validate_encode s t e rows z).mpr hz

abbrev TestInputs (n k a : ℕ) (R : Type) := Word a × Flags n k × (R → Bool)

def accepted (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k) (x : TestInputs n k a R) : Bool :=
  decide (clean x.2.1) && validate s t e (x.1,readGroups x.2.1,x.2.2)

def validBudget (a d n k : ℕ) (J R K : Type) [Fintype J] [Fintype R] [Fintype K] :=
  n*(56*k+107)+(n*(k*51)+(n*k*56+testBudget a d J R K+51))+51

theorem compute_accepted (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (hJ : Fintype.card J < 2^d) (hR : Fintype.card R < 2^d)
    (hK : Fintype.card K < 2^d) :
    Computes (accepted (a:=a) s t e) (validBudget a d n k J R K) := by
  have hx : Projection (fun x : TestInputs n k a R => x.2.1) :=
    Projection.fst.comp Projection.snd
  have hz : Projection (fun x : TestInputs n k a R => x.2.2) :=
    Projection.snd.comp Projection.snd
  have hw := (Computes.proj Projection.fst).pair
    (((compute_groups n k).pre hx).pair (Computes.proj hz))
  rw [zero_add] at hw
  exact ((compute_clean n k).pre hx).conjunction
    (hw.seq (compute_validate s t e hJ hR hK))

theorem accepted_gates (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (hJ : Fintype.card J < 2^d) (hR : Fintype.card R < 2^d)
    (hK : Fintype.card K < 2^d) :
    let b := 1+validBudget a d n k J R K
    Reversible 3 (write (accepted (a:=a) s t e)) b b := by
  simpa only [width_bool] using copy_compute (compute_accepted (a:=a) s t e hJ hR hK)

omit [DecidableEq J] [DecidableEq R] [DecidableEq K] in
/-- The embedding bounds the number of bits in the four fields by nk.
With logarithmic-size counters this gives the Boolean cost in Appendix J. -/
theorem validBudget_le (a d : ℕ) (e : Cell J R K ↪ Fin n × Fin k) :
    1+validBudget a d n k J R K ≤ 2000*(n*k+n+a+1)*(d+1) := by
  have he := Fintype.card_le_of_embedding e
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at he
  have hm := Nat.mul_le_mul_right d he
  unfold validBudget testBudget addBudget
  ring_nf at he hm ⊢
  omega

theorem accepted_iff (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    (rows : Finset J → Finset R) (j : Fin (2^a)) (b : Flags n k) :
    let x := (j,readGroups b)
    accepted s t e (indexWord j,b,bitSet (rows (readTerm e x).2.1)) = true ↔
      clean b ∧ x ∈ (terms a s t rows K).map (encode a e) := by
  intro x
  rw [accepted,Bool.and_eq_true,decide_eq_true_eq]
  exact and_congr_right fun _ => validate_iff s t e rows x

end UnitaryQFT.Encoding.Sparse
