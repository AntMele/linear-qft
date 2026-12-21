import UnitaryQFT.Encoding.CompareDraw
import UnitaryQFT.Encoding.GroupBitsValidity
import UnitaryQFT.Encoding.Panel

/-!
The sampler in Appendix J. The input l to the occupied-row circuit
is read from the decoded panel. Its outputs supply both the support
test and the counter for the final probability correction.
-/
noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {J R K : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a m s t b : ℕ}

def rowIndicators (rows : Finset J → Finset R) (l : J → Bool) : R → Bool :=
  bitSet (rows (univ.filter fun i => l i = true))

def keyCount (e : Cell J R K ↪ Fin n × Fin k) (rows : Finset J → Finset R)
    (x : Key a n k) : ℕ := (rows (readTerm e x).2.1).card

def keySet (a s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k) (rows : Finset J → Finset R) :=
  (terms a s t rows K).map (encode a e)

def rowInput (e : Cell J R K ↪ Fin n × Fin k) (u : Raw a n k m) :=
  fun i => columns e (rawKey u).2 (.inl i)

def rowList (e : Cell J R K ↪ Fin n × Fin k) (rows : Finset J → Finset R)
    (u : Raw a n k m) := bitSet (rows (readTerm e (rawKey u)).2.1)

private theorem flags_proj (a n k m : ℕ) :
    Projection (fun u : Raw a n k m => u.2.2.1) :=
  Projection.fst.comp (Projection.snd.comp Projection.snd)

theorem rowList_compute (e : Cell J R K ↪ Fin n × Fin k) {rows : Finset J → Finset R}
    (ho : Computes (rowIndicators rows) b) :
    Computes (rowList (a:=a) (m:=m) e rows) (n*(k*51)+b) := by
  have hp : Projection (fun x : Panel n k => fun i : J => columns e x (.inl i)) :=
    fun z => (columns_proj e) (.inl z.1,z.2)
  have hc := (((compute_groups n k).pre (flags_proj a n k m)).map hp).seq ho
  convert hc using 1
  funext u
  unfold rowList rowIndicators
  congr 2
  ext i
  simp [readTerm,recover,rawKey]

omit [DecidableEq J] [DecidableEq R] [DecidableEq K] in
theorem field_sizes (e : Cell J R K ↪ Fin n × Fin k) :
    Fintype.card J < 2 ^ countWidth (n*k) ∧ Fintype.card R < 2 ^ countWidth (n*k) ∧
      Fintype.card K < 2 ^ countWidth (n*k) := by
  have he := Fintype.card_le_of_embedding e
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at he
  have := (width_count (n*k)).2.1
  omega

def validationCost (a n k b : ℕ) (J R K : Type) [Fintype J] [Fintype R] [Fintype K] :=
  n*(k*51) + (n*(k*51)+b) + (n*k*56+testBudget a (countWidth (n*k)) J R K+51)

theorem valid_compute (s t : ℕ) (e : Cell J R K ↪ Fin n × Fin k)
    {rows : Finset J → Finset R} (ho : Computes (rowIndicators rows) b) :
    Computes (rawValid (m:=m) (keySet a s t e rows)) (validationCost a n k b J R K) := by
  obtain ⟨hJ,hR,hK⟩ := field_sizes e
  have hj : Projection (fun u : Raw a n k m => u.2.1) := Projection.fst.comp Projection.snd
  have hd := ((compute_groups n k).pre (flags_proj a n k m)).pair (rowList_compute e ho)
  have hc := ((Computes.proj hj).pair hd).seq (compute_validate s t e hJ hR hK)
  rw [zero_add] at hc
  change Computes _ (validationCost _ _ _ _ _ _ _) at hc
  convert hc using 1
  funext u
  apply Bool.eq_iff_iff.mpr
  rw [rawValid,decide_eq_true_eq]
  have hi : indexWord (rawKey u).1 = u.2.1 := ZMod.natCast_zmod_val _
  have he := validate_iff s t e rows (rawKey u)
  rw [hi] at he
  exact he.symm

def rowsCost (n k m b : ℕ) (R : Type) [Fintype R] :=
  n*(k*51)+b+Fintype.card R*addBudget (countWidth m)

theorem count_compute (e : Cell J R K ↪ Fin n × Fin k)
    {rows : Finset J → Finset R} (ho : Computes (rowIndicators rows) b) :
    Computes (rawCount (m:=m) (a:=a) (keyCount e rows)) (rowsCost n k m b R) := by
  have hp (i : R) : Projection (fun x : R → Bool => x i) :=
    fun j => .inr ⟨(i,j),fun _ => rfl⟩
  have hc := Computes.weightedCount (f:=id) (fun i => Computes.proj (hp i))
    (1:Word (countWidth m))
  rw [zero_add] at hc
  have hh := (rowList_compute (a:=a) (m:=m) e ho).seq hc
  convert hh using 1
  funext u
  simp [rawCount,keyCount,rowList,bitSet]

theorem key_bounds (e : Cell J R K ↪ Fin n × Fin k) {rows : Finset J → Finset R}
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (x : Key a n k) (hx : x ∈ keySet a s t e rows) :
    weight x+2 ≤ keyCount e rows x ∧ keyCount e rows x ≤ m := by
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hx
  obtain ⟨_,_,hS,ht,_⟩ := mem_filter.mp hz
  obtain ⟨ha,hb⟩ := hs _ hS ht
  rw [keyCount,read_encoded]
  exact ⟨(Nat.add_le_add_right (encoded_width e hz) 2).trans ha,hb⟩

def selector (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ) (rows : Finset J → Finset R)
    (u : Raw a n k m) :=
  selection (keySet a s t e rows) (keyCount e rows) u

/-- Both counters fit whenever the validity tests succeed. -/
theorem selector_no_overflow (e : Cell J R K ↪ Fin n × Fin k) {rows : Finset J → Finset R}
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m)
    (u : Raw a n k m) (hv : rawValid (keySet a s t e rows) u = true) :
    let h := keyCount e rows (rawKey u)
    let w := weight (rawKey u)
    let d := countWidth m
    (h : Word d).val = h ∧ (w : Word d).val = w ∧
      ((h : Word d) - w).val = h-w ∧ 2 ≤ h-w ∧ h-w ≤ m := by
  intro h w d
  have hb : w + 2 ≤ h ∧ h ≤ m := key_bounds e hs _ (of_decide_eq_true hv)
  have ht : m < 2^d := (width_count m).2.1
  have he : (h : Word d).val = h := ZMod.val_natCast_of_lt (by omega)
  have hw : (w : Word d).val = w := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_sub (by omega),he,hw]
  omega

end UnitaryQFT.Encoding.Sparse
