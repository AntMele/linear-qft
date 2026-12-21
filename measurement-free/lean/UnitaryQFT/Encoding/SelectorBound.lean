import UnitaryQFT.Encoding.SelectorBoundCost
import UnitaryQFT.Synthesis.Finite

/-! The selector for a dyadic circuit. Once a term is selected, only
the two reversible maps for loading and signing that term remain to
be supplied. They do not depend on the input words or local phase. -/
noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding Batch Encoding.Sparse
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

variable {α η : ℝ} {C d p k L s l r : ℕ}
    {I R O K : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O]
    {G H : Matrix (Groups R) I ℤ} {E : Matrix K (Groups R) ℤ}
    {A : Matrix O (Encoding.Group R) ℤ}

/-- The two remaining computations use the selected key, its status
bits and a fresh random word. Their common cost includes workspace. -/
def RequestsAt (E : Matrix K (Groups R) ℤ) (A : Matrix O (Encoding.Group R) ℤ)
    (s cost : ℕ) (hk : 0 < k) : Prop :=
  ∃ change : Change (Groups R) (ThreeRows O),
    PivotMean (allGroups A) (nextMap R O) (occupied A) change ∧
    let e := layout (Groups R) (Groups R) K hk
    let f := request e (payload (a:=Nat.clog 2 s) E change s)
    Computes (fun z => loadValue (f z)) cost ∧ Computes (fun z => controlPair (f z)) cost

private theorem weaken {X Y B : Type} [Reg X] [Reg Y] [Reg B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B]
    {F : Y → X → ℂ} {f g : X → ℂ} {m : ℕ} (h : Decoded m l l B F f)
    (hr : l ≤ r) (he : ∀ x, f x = g x) :
    Decoded m r r B F g := by
  obtain ⟨w, hw, ht, hu⟩ := h
  exact ⟨w, fun x => by rw [← he, hw], ht.mono hr hr, hu.mono hr hr⟩

theorem selected_of_requests (hc : CodesFor α η C d k G H E A)
    (hi : Fintype.card I ≤ 2^p) (hs : p+1 ≤ s) (hr : k*(3*s) ≤ Fintype.card I)
    (hk : 0 < k) (h : RequestsAt E A s (L*Fintype.card I*s) hk)
    {f : Pair s → ℂ} (hf : ∀ y, f (0,y) = 1) :
    Selected G H E A f (len I α k) (samplerBound C d L*Fintype.card I*s) := by
  obtain ⟨change,hp,hl,hf'⟩ := h
  have hs' : 1 ≤ s := by omega
  have ha : Nat.clog 2 s ≤ s :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr Nat.lt_two_pow_self.le
  obtain ⟨_,_,how⟩ := system_properties hc hs' hr ha
  have ⟨hm,hd⟩ := sampler_cost hc hi hs hr (le_refl (L*Fintype.card I*s))
    (le_refl (L*Fintype.card I*s))
  obtain ⟨hcode,hdist,hsize,hn,hα,hη,hpos,_,he⟩ := hc
  have hsel := (skew_selector hcode hdist hsize hn.1 hα hη hpos hk he hs' hr).1.mono
    (skewCost_le hcode hsize hk hs' hr)
  let e := layout (Groups R) (Groups R) K hk
  let v := payload (a:=Nat.clog 2 s) E change s
  let F := sample G H (allGroups A) (nextMap R O) E f
  refine ⟨_,hm,fun b => ?_⟩
  have hw := computed_decoder (B:=LocalWork I (Groups R) K s (Word b))
    e s (occupied A) v how hsel F hl hf'
  exact weaken hw hd
    (signed_batch_eq hp G H E (len I α k) f hf (Nat.le_pow_clog (by decide : 1 < 2) s))

def RequestCost (α η : ℝ) (C d k L : ℕ) : Prop :=
  ∀ p : ℕ, 16 ≤ p → threshold k ≤ 2^p →
  let I := Fin (2*(pairIndex p+1))
  let s := 2*wordWidth p
  ∀ (R K O : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O]
    (G H : Matrix (Groups R) I ℤ) (E : Matrix K (Groups R) ℤ)
    (A : Matrix O (Encoding.Group R) ℤ) (hc : CodesFor α η C d k G H E A),
    RequestsAt E A s (L*Fintype.card I*s) hc.2.2.2.2.2.2.2.1

theorem sampling_of_requests (h : RequestCost α η C d k L) :
    SamplingCost α η C d k (samplerBound C d L) := by
  intro p hp hlarge I s R K O _ _ _ _ _ _ _ G H E A hc f hf
  letI : Nonempty I := ⟨⟨0,by omega⟩⟩
  have hi : Fintype.card I ≤ 2^p := by
    rw [Fintype.card_fin, ← pack_size hp]
    exact Nat.le_mul_of_pos_left _ (by unfold wordWidth; positivity)
  have hs : p+1 ≤ s := by
    have hu := (word_range p).1
    rw [← pow_succ',Nat.clog_pow _ _ (by decide)] at hu
    unfold s
    omega
  have hr : k*(3*s) ≤ Fintype.card I := by
    rw [Fintype.card_fin]
    exact large_words hp hlarge
  exact selected_of_requests hc hi hs hr hc.2.2.2.2.2.2.2.1
    (h p hp hlarge R K O G H E A hc) hf

end UnitaryQFT.Dyadic
