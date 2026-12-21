import UnitaryQFT.Synthesis.Program

/-! Composition with the power-of-two transform. The subword phase
is used at full word width here. This variant needs no width reduction
for gate existence and gives no bound on classical generation time. -/
noncomputable section
namespace UnitaryQFT.Dyadic
open LinearQFT LinearQFT.Circuit Finset Matrix Encoding
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {α η : ℝ} {C d k l g p : ℕ}

theorem cubed (hp : 16 ≤ p) : (p+1)^3 ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ 2 p]
    have h : (p+1+1)^3 ≤ 2*(p+1)^3 := by
      nlinarith [Nat.mul_le_mul_right (p^2) hp,Nat.mul_le_mul_right p hp]
    exact h.trans (by nlinarith)

def threshold (k : ℕ) := 2^(6*512^2*k)

theorem large_words (hp : 16 ≤ p) (h : threshold k ≤ 2^p) :
    k*(3*(2*wordWidth p)) ≤ 2*(pairIndex p+1) := by
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  have hw := (word_range p).2
  have hn : 0 < wordWidth p := by unfold wordWidth; positivity
  apply Nat.le_of_mul_le_mul_left _ hn
  rw [pack_size hp]
  calc
    _ = 6*k*(wordWidth p)^2 := by ring
    _ ≤ 6*k*(512*(p+1))^2 := by gcongr
    _ = (6*512^2*k)*(p+1)^2 := by ring
    _ ≤ (p+1)*(p+1)^2 := Nat.mul_le_mul_right _ (by omega)
    _ = (p+1)^3 := by ring
    _ ≤ _ := cubed hp

/-- Only the cost of the signed selection is charged to this hypothesis.
The input arithmetic and all calls to the local gate are handled separately. -/
def SamplingCost (α η : ℝ) (C d k l : ℕ) : Prop :=
  ∀ p : ℕ, 16 ≤ p → threshold k ≤ 2^p →
  let I := Fin (2*(pairIndex p+1))
  let s := 2*wordWidth p
  ∀ (R K O : Type) [Fintype R] [DecidableEq R] [Nonempty R]
    [Fintype K] [DecidableEq K] [Fintype O] [DecidableEq O]
    (G H : Matrix (Batch.Groups R) I ℤ) (E : Matrix K (Batch.Groups R) ℤ)
    (A : Matrix O (Encoding.Group R) ℤ), CodesFor α η C d k G H E A →
    ∀ f : Batch.Pair s → ℂ, (∀ y, f (0,y) = 1) →
    Selected G H E A f (len I α k) (l*Fintype.card I*s)

theorem signed_from_local (hc : LocalProducts g)
    (hs : ∀ (α η : ℝ) (C d k : ℕ), ∃ l : ℕ, SamplingCost α η C d k l) :
    ∃ (β : ℝ) (C K G : ℕ), 0 < β ∧ SignedBatches β C K G := by
  classical
  obtain ⟨α,η,C,d,k,hβ,hk,systems'⟩ := systems
  obtain ⟨l,h⟩ := hs α η C d k
  refine ⟨subrate α k,C,threshold k,2*workBound C d g l,hβ,?_⟩
  intro p j hp hj
  have hh : threshold k ≤ 2^p :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos j)).trans hj
  let I := Fin (2*(pairIndex p+1))
  let s := 2*wordWidth p
  have hw : 1 ≤ s := by change 0 < 2*(2^exponent p); positivity
  letI : Nonempty I := ⟨⟨0,by omega⟩⟩
  obtain ⟨R,K,O,fr,fk,fo,G,H,E,A,ha⟩ := systems' I
  letI : Nonempty R := groups_nonempty ha.1
  obtain ⟨f,hzero,hf,hδ,hu⟩ := hc s hw
  have hf' (y) : Batch.localGate f (0,y) = 1 := by simp [Batch.localGate,hzero]
  have hsel := h p hp hh R K O G H E A ha (Batch.localGate f) hf'
  have hg := grouped_batch ha hw hu hsel
  have hr : Fintype.card I = 2*(pairIndex p+1) := Fintype.card_fin _
  obtain ⟨hb,_,_⟩ := system_properties ha hw
    (by rw [hr]; exact large_words hp hh) (le_refl s)
  have he : len I α k = Batch.cutoff (subrate α k) (2*(pairIndex p+1)) := by unfold Encoding.len; rw [hr]
  rw [he] at hg
  refine ⟨R,K,ThreeRows O → Bool,fr,inferInstance,fk,inferInstance,inferInstance,
    inferInstance,G,H,E,randomMap (allGroups A) (nextMap R O),occupied A,f,
    hb,occupied_lower _,hzero,hf,hδ,_,hg.mono ?_,?_⟩
  · rw [hr,← pack_size hp]
    unfold s
    exact le_of_eq (by ring)
  · simp

/-- A common constant for both resource bounds, once the four
synthesis estimates have been proved. None may depend on the input
length or on the target precision. -/
theorem conditional_circuit_bounds {K₁ G₁ K₂ G₂ : ℕ}
    (hc : Cores K₁ G₁) (hp : LocalProducts g)
    (hs : ∀ (α η : ℝ) (C d k : ℕ), ∃ l : ℕ, SamplingCost α η C d k l)
    (ht : Selections K₂ G₂) :
    ∃ D : ℕ, (∀ n : ℕ, 0 < n → ∀ ε : ℝ, 0 < ε →
      Both n ε (D * (n + precision ε)) (D * (precision ε + Nat.clog 2 (2*n)))) ∧
      (∀ n : ℕ, 0 < n → Both n (1/(2:ℝ)^n) (D*n) (D*n)) := by
  obtain ⟨_,_,_,_,hβ,hs'⟩ := signed_from_local hp hs
  obtain ⟨u,hu⟩ := upper_of_selections hβ hc hs' ht
  obtain ⟨v,hv⟩ := exponential_of_selections hβ hc hs' ht
  have grow {n x y a b : ℕ} {ε : ℝ} (h : Both n ε x y) (hx : x ≤ a) (hy : y ≤ b) :
      Both n ε a b := ⟨h.1.mono hx hy,h.2.mono hx hy⟩
  refine ⟨max u v,fun n hn ε he => grow (hu n hn ε he) ?_ ?_,
    fun n hn => grow (hv n hn) ?_ ?_⟩
  all_goals exact Nat.mul_le_mul_right _ (by omega)

end UnitaryQFT.Dyadic
