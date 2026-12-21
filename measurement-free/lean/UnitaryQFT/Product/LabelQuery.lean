import UnitaryQFT.Product.LabelRead
import UnitaryQFT.Product.TinyWeights

/-! A sampler only needs to output a rejection or an ordered list of
Taylor labels. We account for recovering the coefficient signs, reading
the selected bits and forming the three output flags, including the
restoration of temporary qubits. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding

variable {s p q t b c : ℕ}

abbrev Packed (s q : ℕ) := Bool × Word (logSize s) × (Positions s q → Padded s)

def Encodes (o : Option (Terms s p q)) (z : Packed s q) : Prop :=
  match o with
  | none => z.1 = false
  | some j => z.1 = true ∧ z.2.1.val = j.1.val ∧ ∀ i : Fin j.1.val,
      z.2.2 (Fin.castLE (show j.1.val ≤ degree s q by omega) i) = pack (j.2 i)

abbrev Intermediate (s q : ℕ) := (Bool × Word (logSize s)) × Bus s q

def prepare (p : ℕ) (v : Shift s × Packed s q) : Intermediate s q :=
  ((v.2.1,v.2.2.1),v.1,headers p q v.2.2.2)

def loadBits (v : Intermediate s q) : Bool × Data s q :=
  (v.1.1,v.1.2,v.2.2,fetch v.2)

theorem prepare_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s) :
    Computes (prepare (s:=s) (q:=q) p) (288000*s) := by
  have ha : Projection (fun v : Shift s × Packed s q => (v.2.1,v.2.2.1)) :=
    projPair (Projection.fst.comp Projection.snd)
      (Projection.fst.comp (Projection.snd.comp Projection.snd))
  have hr : Projection (fun v : Shift s × Packed s q => v.2.2.2) :=
    Projection.snd.comp (Projection.snd.comp Projection.snd)
  have hc := (headers_cost (R:=Positions s q) hp hq hs (by rw [Fintype.card_fin])).pre hr
  have hu := (Computes.proj ha).pair ((Computes.proj Projection.fst).pair hc)
  rw [zero_add,zero_add] at hu
  exact hu

theorem loadBits_cost (h : Computes (readAt (s:=s) (q:=q)) b) :
    Computes (loadBits (s:=s) (q:=q)) (2*b) := by
  have ha : Projection (fun v : Intermediate s q => v.1.1) :=
    Projection.fst.comp Projection.fst
  have hb : Projection (fun v : Intermediate s q => v.1.2) :=
    Projection.snd.comp Projection.fst
  have hc : Projection (fun v : Intermediate s q => v.2.2) :=
    Projection.snd.comp Projection.snd
  have hh := (Computes.proj ha).pair ((Computes.proj hb).pair
    ((Computes.proj hc).pair ((fetch_cost h).pre Projection.snd)))
  rw [zero_add,zero_add,zero_add] at hh
  exact hh

theorem prepared_ready (hp : p = 8*q) (hq : 0 < q) (hs : p ≤ s)
    {j : Terms s p q} {z : Packed s q} (hz : Encodes (some j) z) (w : Shift s) :
    Ready j w (loadBits (prepare p (w,z))).2 := by
  refine ⟨hz.2.1,fun i => ?_⟩
  simp only [loadBits,prepare,fetch,headers,hz.2.2 i,header_pack hp hq hs]
  exact ⟨trivial,reads_describe (by omega) _ _⟩

theorem query_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hread : Computes (readAt (s:=s) (q:=q)) b)
    {r : Word t → Option (Terms s p q)} {encode : Word t → Packed s q}
    (hc : Computes encode c) (he : ∀ z, Encodes (r z) (encode z)) :
    ∃ f : Shift s × Word t → Flags, Computes f (c+2*b+298400*s+180) ∧
      ∀ z, flagValue (f z) = query r z := by
  obtain ⟨f,hf,hno,hyes⟩ := evaluate_cost p hq
  have hg := (Computes.proj (show Projection (fun v : Shift s × Word t => v.1)
    from Projection.fst)).pair (hc.pre Projection.snd)
  have hh := ((hg.seq (prepare_cost hp hq hs)).seq (loadBits_cost hread)).seq hf
  refine ⟨_,hh.mono (by omega),?_⟩
  rintro ⟨w,z⟩
  have hx := he z
  change flagValue (f (loadBits (prepare p (w,encode z)))) = (r z).elim 0 (fun j => value j w)
  change flagValue (f ((encode z).1,(loadBits (prepare p (w,encode z))).2)) = _
  cases e : r z with
  | none =>
    rw [e] at hx
    rw [show (encode z).1 = false from hx,hno]
    rfl
  | some j =>
    rw [e] at hx
    rw [hx.1]
    exact hyes _ _ _ (prepared_ready hp (by rw [hq,paperWidth]; positivity) hs hx w)

theorem sampler_of_labels (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s)
    (hread : Computes (readAt (s:=s) (q:=q)) b)
    {r : Word t → Option (Terms s p q)} {encode : Word t → Packed s q}
    (hc : Computes encode c) (he : ∀ z, Encodes (r z) (encode z))
    (hr : ∀ j, |frequency r j - ‖amplitude j‖| ≤ 1/(2:ℝ)^(29*s)) :
    Sampler s p q (t+c+2*b+298400*s+180) := by
  obtain ⟨f,hf,hg⟩ := query_cost hp hq hs hread hc he
  exact ⟨t,by omega,r,f,hr,hg,hf.mono (by omega)⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
