import UnitaryQFT.Product.LabelPhase

/-! Evaluation after reading the addressed input bits. The degree
selects a prefix, so the remaining records and bits can be arbitrary.
A separate Boolean flag records whether the sampler accepted. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Finset Taylor Voting.Sort

variable {s p q : ℕ}

abbrev Positions (s q : ℕ) := Fin (degree s q)
abbrev Data (s q : ℕ) :=
  Word (logSize s) × (Positions s q → Header s) × (Positions s q → Bool × Bool)

def chosen (v : Data s q) (i : Positions s q) : Slot :=
  if i.val+1 ≤ v.1.val then testSlot (v.2.1 i) (v.2.2 i) else (true,false,false,false)

def Ready (j : Terms s p q) (w : Shift s) (v : Data s q) :=
  v.1.val = j.1.val ∧ ∀ i : Fin j.1.val,
    let k := Fin.castLE (show j.1.val ≤ degree s q by omega) i
    v.2.1 k = describe (j.2 i) ∧ v.2.2 k = (readX (j.2 i) w.1, readY (j.2 i) w.2)

private theorem test_cost (s : ℕ) :
    Computes (fun z : Header s × Bool × Bool => testSlot z.1 z.2) 56 := by
  have hx : Projection (fun z : Header s × Bool × Bool => z.2.1) :=
    Projection.fst.comp Projection.snd
  have hy : Projection (fun z : Header s × Bool × Bool => z.2.2) :=
    Projection.snd.comp Projection.snd
  have hp : Projection (fun z : Header s × Bool × Bool => z.1.2.1) :=
    Projection.fst.comp (Projection.snd.comp Projection.fst)
  have hc := (Computes.proj hx).conjunction (Computes.proj hy)
  have hn := (Computes.proj (Projection.fst.comp hp)).negate
  have hm := Computes.proj (projPair (Projection.snd.comp hp) (Projection.const true))
  exact hc.pair (hn.pair hm)

theorem chosen_cost (i : Positions s q) :
    Computes (fun v : Data s q => chosen v i) (1100*(logSize s+1)) := by
  have ha : Projection (fun v : Data s q => v.2.1 i) :=
    (get_proj i).comp (Projection.fst.comp Projection.snd)
  have hb : Projection (fun v : Data s q => v.2.2 i) :=
    (get_proj i).comp (Projection.snd.comp Projection.snd)
  have hc := (Computes.threshold (logSize s) (i.val+1)).pre
    (show Projection (fun v : Data s q => v.1) from Projection.fst)
  have hd := (test_cost s).pre (projPair ha hb)
  convert (controlled_value hc hd (true,false,false,false)).mono
    (show _ ≤ 1100*(logSize s+1) by simp only [Slot,Flags,width_prod,width_bool]; omega) using 1
  funext v
  simp [chosen]

theorem ready_value {j : Terms s p q} {w : Shift s} {v : Data s q}
    (h : Ready j w v) : value j w =
      if decide (∀ i, (chosen v i).1 = true)
      then unitPart (∏ i, flagValue (chosen v i).2) else 0 := by
  have hle : j.1.val ≤ degree s q := by omega
  have hc (i : Fin j.1.val) : chosen v (Fin.castLE hle i) = termSlot (j.2 i) w := by
    have hh := h.2 i
    dsimp only at hh
    simp [chosen,h.1,show i.val+1 ≤ j.1.val from i.isLt,hh,termSlot]
  have hi (i : Positions s q) (hn : ¬ i.val < j.1.val) :
      chosen v i = (true,false,false,false) := by
    rw [chosen,h.1,if_neg (by omega)]
  have he : (∀ i, (chosen v i).1 = true) ↔ ∀ i, (termSlot (j.2 i) w).1 = true := by
    constructor
    · intro ha i
      rw [← hc]
      exact ha _
    · intro ha i
      by_cases hn : i.val < j.1.val
      · exact (congrArg Prod.fst (hc ⟨i.val,hn⟩)).trans (ha _)
      · rw [hi i hn]
  have hw : (∏ i, flagValue (termSlot (j.2 i) w).2) = ∏ i, flagValue (chosen v i).2 := by
    apply Fintype.prod_of_injective (Fin.castLE hle) (Fin.castLE_injective hle)
    · intro i hn
      rw [hi i (fun hh => hn ⟨⟨_,hh⟩,rfl⟩)]
      simp [flagValue]
    · intro i
      rw [hc]
  rw [term_value,hw]
  simp only [decide_eq_true_eq,he]

theorem evaluate_cost (p : ℕ) (hq : q = paperWidth s) :
    ∃ b : Bool × Data s q → Flags, Computes b (10400*s+180) ∧
      (∀ v, flagValue (b (false,v)) = 0) ∧
      ∀ (j : Terms s p q) w v, Ready j w v → flagValue (b (true,v)) = value j w := by
  obtain ⟨b,hb,he⟩ := aggregate (f:=chosen (s:=s) (q:=q)) chosen_cost
  refine ⟨b,hb.mono ?_,fun v => by simp [he],fun j w v hh => ?_⟩
  · have hm := label_budget (R:=Positions s q) hq (by rw [Fintype.card_fin])
    have hn := Nat.mul_le_mul_left (Fintype.card (Positions s q))
      (show 1100*(logSize s+1)+200 ≤ 1300*(logSize s+1) by omega)
    rw [Nat.mul_left_comm _ 1300] at hn
    omega
  · simp [he,ready_value hh]

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
