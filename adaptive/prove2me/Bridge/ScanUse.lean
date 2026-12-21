import Bridge.Scan
import Bridge.Coordinates
import LinearQFT.Circuit.Program

/-! Two uses of single-wire measurements: readout and uniform random bits. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms

variable {A B R I : Type} [Reg A] [Reg B] [Reg R] [Reg I] {w : ℕ}

private def keep (x : Place w ((A × B) × R)) : Place w (A × R) :=
  let f : Pos A ⊕ Pos R ↪ (Pos A ⊕ Pos B) ⊕ Pos R :=
    ⟨Sum.map Sum.inl id, by
      rintro (a|r) (b|s) <;> simp⟩
  f.trans x

private theorem keep_on (x : Place w ((A × B) × R)) (a : A) (b : B) (r : R)
    (j : Fin w) (hj : j ∉ Set.range (snd (fst x))) :
    loc (keep x) (a,r) j = loc x ((a,b),r) j := by
  by_cases hx : j ∈ Set.range x
  · obtain ⟨((i|i)|i),rfl⟩ := hx
    · exact (loc_on (keep x) (a,r) (.inl i)).trans (loc_on x ((a,b),r) (.inl (.inl i))).symm
    · exact (hj ⟨i,rfl⟩).elim
    · exact (loc_on (keep x) (a,r) (.inr i)).trans (loc_on x ((a,b),r) (.inr i)).symm
  rw [loc_off _ hx,loc_off]
  rintro ⟨i,rfl⟩
  cases i with
  | inl i => exact hx ⟨.inl (.inl i),rfl⟩
  | inr i => exact hx ⟨.inr i,rfl⟩

private theorem keep_off (x : Place w ((A × B) × R)) (a : A) (r : R) (i : Pos B) :
    loc (keep x) (a,r) (snd (fst x) i) = false := by
  apply loc_off
  rintro ⟨(j|j),hj⟩
  · exact Sum.inl_ne_inr (Sum.inl.inj (x.injective
      (show x (.inl (.inl j)) = x (.inl (.inr i)) from hj)))
  · exact Sum.inr_ne_inl (x.injective (show x (.inr j) = x (.inl (.inr i)) from hj))

private theorem read_entry [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    (x : Place w ((A × B) × R)) (V : Sq B) (i : B) :
    enc (keep x) * onLeft ((measureRight A V).K i) R =
      weighted (fun z : (A × B) × R => loc (keep x) (z.1.1,z.2)) (fun z => V i z.1.2) := by
  ext u ⟨⟨a,b⟩,r⟩
  rw [left_entry]
  simp [measureRight,readRight_mul,onRight_apply,enc,col,weighted,mul_ite,ite_mul]

private theorem uniform_entry [Fintype I] [Nonempty I] (x : Place w A) (i : I) :
    (Real.sqrt ((Law.uniform I).mass i) : ℂ) • enc x =
      weighted (loc x) (fun _ => ∏ j, LinearQFT.hadamard (atBit i j) false) := by
  have hc : Fintype.card I = 2 ^ width I := by
    simpa [width] using Fintype.card_congr (Reg.enc (A := I))
  have hs : (Real.sqrt ((Law.uniform I).mass i) : ℂ) = sc 1 ^ width I := by
    rw [← sc_digits]
    simp [Law.uniform,hc,sc, Real.sqrt_inv]
  ext u a
  rw [hs]
  simp [weighted,LinearQFT.hadamard,enc,col,width,mul_ite]

/-- Scan in the prescribed order, with the input wires permuted as in the readout. -/
theorem read [Fintype A] [Fintype B] [Fintype R]
    [DecidableEq A] [DecidableEq B] [DecidableEq R]
    {P g : ℕ} {V : Sq B} (h : Readout P V g) (x : Place w ((A × B) × R)) :
    ∃ y : Place w (A × R), snd y = snd x ∧
      Runs (enc x) (fun i : B => enc y * onLeft ((measureRight A V).K i) R) (2 * width B) := by
  let t : Place w B := h.wire.toEmbedding.trans (snd (fst x))
  let z := fun d : (A × B) × R => loc (keep x) (d.1.1,d.2)
  have hz : ∀ d j, z d (t j) = false := fun d j => keep_off x _ _ (h.wire j)
  have ho : ∀ d q, q ∉ Set.range t → z d q = loc x d q := by
    rintro ⟨⟨a,b⟩,r⟩ q hq
    apply keep_on
    rintro ⟨i,rfl⟩
    exact hq ⟨h.wire.symm i,congrArg (snd (fst x)) (h.wire.apply_symm_apply i)⟩
  have he (d : (A × B) × R) (j : Pos B) : loc x d (t j) = atBit d.1.2 (h.wire j) :=
    loc_on x d (.inl (.inr (h.wire j)))
  refine ⟨keep x,rfl,?_⟩
  simpa only [read_entry, h.row, he, z] using!
    (scan t h.time h.gate (fun i j => (h.cost i j).iso) h.causal (loc x) z hz ho)

/-- A Hadamard measurement of fresh zero wires gives uniform outcomes and
returns those wires to zero, ready for the continuation. -/
theorem coins [Fintype I] [Nonempty I] (x : Place w A) (hw : width A + width I ≤ w) :
    Runs (enc x) (fun i : I => (Real.sqrt ((Law.uniform I).mass i) : ℂ) • enc x)
      (2 * width I) := by
  obtain ⟨y,hy⟩ := enlarge x I hw
  have hz (a : A) (j : Pos I) : loc x a (snd y j) = false := by
    rw [← hy, ← loc_zero]
    exact (loc_on y (a,zeros I) (.inr j)).trans (at_zero j)
  simpa only [uniform_entry, hz] using!
    (scan (snd y) (fun _ => 0) (fun _ _ => LinearQFT.hadamard)
      (fun _ _ => hadamard_iso) (fun _ _ _ _ => rfl) (loc x) (loc x) hz (fun _ _ _ => rfl))

end LinearQFT.Bridge
