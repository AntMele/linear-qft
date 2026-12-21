import UnitaryQFT.Encoding.Selector

/-!
The physical selector has exactly the three possible outcomes in the
signed sum. Its output bit strings encode the index and four subsets
in their original positions. Term identifiers are used for semantics
only. No lookup of an encoded identifier is charged as a wiring.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {J R K : Type} [Fintype J] [DecidableEq J] [Fintype R] [DecidableEq R]
    [Fintype K] [DecidableEq K] {n k a m s t b : ℕ}

theorem draw_congr {f g : Key a n k → ℕ} (T : Finset (Key a n k))
    (h : ∀ x ∈ T, f x = g x) (u : Seed a n k m) :
    draw T f u = draw T g u := by
  let x := (u.2.1, readGroups u.2.2.1)
  by_cases hx : x ∈ T
  · have hs := h x hx
    unfold x at hs
    simp [draw,hs]
  · unfold x at hx
    simp [draw,hx]

def assignedTerm (e : Cell J R K ↪ Fin n × Fin k) (v : Selection a n k) :=
  (interpret v).map fun z => z.map (readTerm e)

theorem selector_correct (e : Cell J R K ↪ Fin n × Fin k) (s t : ℕ)
    (rows : Finset J → Finset R) (u : Raw a n k m) :
    assignedTerm e (selector e s t rows u) = TermDraw e s t rows (rawSeed u) := by
  let h := encodeValue (a := a) e (fun x => (rows x.2.1).card) 0
  let T := keySet a s t e rows
  have hh (x : Key a n k) (hx : x ∈ T) : keyCount e rows x = h x := by
    obtain ⟨z,_,rfl⟩ := mem_map.mp hx
    rw [keyCount,read_encoded]
    unfold h; rw [encode_eq]
  rw [assignedTerm,selector,selection_exact,draw_congr T hh]
  change ((draw T h (rawSeed u)).map _) =
    ((draw T h (rawSeed u)).map (fun b => b.bind (encodeValue e some none)))
  cases he : draw T h (rawSeed u) with
  | none => rfl
  | some z =>
    cases z with
    | none => rfl
    | some x =>
      obtain ⟨z,_,rfl⟩ := mem_map.mp (draw_valid _ _ _ he)
      simp [read_encoded,encode_eq]

/-- All raw words correspond bijectively to the sampler's random bits.
This relabeling is used only to evaluate a sum. -/
def seedEquiv (a n k m : ℕ) : Raw a n k m ≃ Seed a n k m :=
  Equiv.ofBijective rawSeed (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · rintro ⟨b,i,g,r⟩ ⟨b',i',g',r'⟩ h
      simp only [rawSeed,Prod.mk.injEq,Fin.mk.injEq] at h
      exact Prod.ext (ZMod.val_injective _ h.1) (Prod.ext (ZMod.val_injective _ h.2.1)
        (Prod.ext h.2.2.1 (ZMod.val_injective _ h.2.2.2)))
    · simp [Raw,Seed])

theorem selector_mean (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    (rows : Finset J → Finset R) (V : Option (Term a J R K) → ℂ)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) :
    (∑ u : Raw a n k m, value V (assignedTerm e (selector e s t rows u))) =
      (2:ℂ)^budget a n k m * ((3/4:ℂ) *
        (V none + ∑ x ∈ terms a s t rows K, V (some x) / 2^(rows x.2.1).card)) := by
  simp_rw [selector_correct]
  exact ((seedEquiv a n k m).sum_comp (fun u => value V (TermDraw e s t rows u))).trans
    (term_sum e rows V hs s)

def controlCost (a n k m b : ℕ) :=
  2*b + 6000*(n*k + n + k + a + m + 1)*(countWidth (n*k) + countWidth m + 1)

omit [DecidableEq J] [DecidableEq R] [DecidableEq K] in
theorem controlCost_le (a m b : ℕ) (e : Cell J R K ↪ Fin n × Fin k) :
    width (Selection a n k) + (112 + compareBudget n k m
      (validationCost a n k b J R K) (rowsCost n k m b R) + (0+n*(k*51))) ≤
      controlCost a n k m b := by
  have hv := validBudget_le a (countWidth (n*k)) e
  have hr := Fintype.card_le_of_embedding e
  simp only [Cell,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at hr
  have hm := Nat.mul_le_mul_right (countWidth m) hr
  simp only [Selection,Panel,Bits,width_prod,width_word,width_array,width_bool,
    Fintype.card_fin,compareBudget,validationCost,rowsCost,controlCost,addBudget]
  unfold validBudget at hv
  ring_nf at hv hr hm ⊢
  omega

theorem selector_alphabet (e : Cell J R K ↪ Fin n × Fin k) (s : ℕ)
    {rows : Finset J → Finset R} (ho : Computes (rowIndicators rows) b)
    (hs : ∀ S : Finset J, S ≠ ∅ → S.card ≤ t →
      a+n+4*k*t+2 ≤ (rows S).card ∧ (rows S).card ≤ m) :
    let l := controlCost a n k m b
    Alphabet (move (write (selector (a:=a) (m:=m) e s t rows))) (9*l) l := by
  have hv := valid_compute (a:=a) (m:=m) s t e ho
  have hh := count_compute (a:=a) (m:=m) e ho
  have h := selection_gates hv hh (key_bounds e hs)
  have hc := controlCost_le a m b e
  exact h.mono (Nat.mul_le_mul_left 9 hc) hc

end UnitaryQFT.Encoding.Sparse
