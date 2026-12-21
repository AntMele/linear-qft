import UnitaryQFT.Synthesis.ScalarCalibrate
import UnitaryQFT.Synthesis.Assembly
import UnitaryQFT.Subword.Overlap

/-! No assumption of exponentially accurate word transforms is needed
for the gate bound. The core only needs constant trace overlap. -/
noncomputable section
namespace UnitaryQFT.Dyadic
open Matrix LinearQFT LinearQFT.Circuit Finset Shifts Twirl
open scoped Matrix.Norms.L2Operator

variable {q k g h r p K G l : ℕ} {d : ℝ}

def extend (z : Batch.Input (Fin r) q) : Args q r :=
  (fun i => scaled (2*q) q (z.1 i).val, fun i => ((z.2 i).val : Word (2*q)))

theorem extend_proj : Projection (extend (q:=q) (r:=r)) := by
  have slice (i : Fin r) : Projection (fun x : Fin r → Word q => x i) :=
    fun j => Or.inr ⟨(i,j),fun _ => rfl⟩
  rintro (⟨i,j⟩|⟨i,j⟩)
  · exact ((Projection.scaledWord q (2*q) q).comp ((slice i).comp Projection.fst)) j
  · exact ((Projection.widen q (2*q)).comp ((slice i).comp Projection.snd)) j

theorem smaller_products (hb : ApproxBlock (products q r) g d) :
    ApproxBlock (productLayer q r) (g + 12*(q*r)) d := by
  have he : productLayer q r = pull extend (products q r) := by
    unfold productLayer pull products
    congr 1
    funext x
    rw [diagonal_apply_eq, Batch.ideal_product,Batch.ideal_product]
    refine prod_congr rfl fun i _ => ?_
    dsimp only [extend]
    rw [χ_scaled_mul (by omega : q ≤ 2*q), ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨U,hu,herr⟩ := hb
  have ht := pull_compiles (extend_proj (q:=q) (r:=r)) hu
  rw [args_width, ← Nat.mul_assoc] at ht
  rw [he]
  exact ⟨_,ht,(pull_error _ _ _).trans herr⟩

/-- Only the overlap of a single q-bit core is required. -/
def Cores (K G : ℕ) : Prop :=
  ∀ p : ℕ, 16 ≤ p → K ≤ 2^p →
    ∃ X : Sq (Word (wordWidth p)), Compiles X (G*wordWidth p) ∧ 1/2 ≤ ‖overlap X‖

theorem core_overlap (even : q/2+q/2 = q) (hq : 0 < q)
    (hd : 4 ≤ q*(2*(k+1))) (width : 8 * Nat.clog 2 (2*(q*(2*(k+1)))) ≤ q)
    (hw : ApproxBlock (WordLayers.transforms q k) g (1/160))
    (hb : ApproxBlock (products q (k+1)) h (1/160)) :
    ∃ X : Sq (Register q k), Compiles X (6*g+2*h+18*(q*(2*(k+1)))) ∧
      9/10 ≤ ‖overlap X‖ := by
  obtain ⟨X,hx,he⟩ := WordLayers.cost even hw hb
  exact ⟨X,hx,Subword.subword_overlap even hq rfl hd width
    ((operator_error_iff _ _ (by norm_num)).mpr (he.trans (by norm_num)))⟩

theorem power_room (hp : 16 ≤ p) : 20 * (pairIndex p+1) ≤ 2^wordWidth p := by
  have hs := pack_size hp
  have hq := (word_range p).1
  rw [← pow_succ', Nat.clog_pow _ _ (by decide)] at hq
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : p ≤ wordWidth p)
  exact le_trans (by nlinarith) he

def bankFactor (G : ℕ) := 303*(315*G + 3000000)

private theorem bank_cost {P : ℕ} (hq : 0 < q) (hr : 0 < r)
    (hs : q*r ≤ P) (hl : l+7 ≤ P) (G : ℕ) :
    finalCost (amplifiedCost q r (G*q) (G*P + 12*(q*r)) q) (l+7) ≤ bankFactor G * P := by
  have h₁ : r ≤ P := (Nat.le_mul_of_pos_left _ hq).trans hs
  have h₂ : q ≤ P := (Nat.le_mul_of_pos_right _ hr).trans hs
  have h₃ := Nat.mul_le_mul_left G hs
  have h₄ := Nat.mul_le_mul_left G h₂
  unfold finalCost amplifiedCost bankFactor
  dsimp only
  ring_nf at h₃ h₄ hs ⊢
  omega

theorem words_from_cores (hc : Cores K G) (hb : PhaseBatches K G) :
    WordTransforms (8*(K+1)) (bankFactor G) := by
  intro p l hp hl
  obtain ⟨X,hx,hβ⟩ := hc p hp (by nlinarith)
  have ht := hb p (l+7) hp (by nlinarith) (pairIndex p+1) (by omega)
  have he := parallel_calibrated hx hβ (smaller_products ht) (power_room hp) (l+7)
  have hq : 0 < wordWidth p := by unfold wordWidth; positivity
  have hs : wordWidth p*(pairIndex p+1) ≤ 2^p := by
    rw [← pack_size hp]
    exact Nat.mul_le_mul_left _ (by omega)
  refine he.mono (bank_cost hq (by omega) hs (by nlinarith) G) ?_
  rw [pow_add]
  field_simp
  norm_num

theorem finite_from_cores (hc : Cores K G) (hb : PhaseBatches K G)
    (ht : ResidualTests K G) :
    FiniteImplementation (5*(8*(K+1)+1)) (13*bankFactor G+2600) := by
  have hg : G ≤ bankFactor G := by unfold bankFactor; omega
  apply finite_of_parts (words_from_cores hc hb)
  · intro p l hp hl r hr
    exact (hb p l hp (by nlinarith) r hr).mono (Nat.mul_le_mul_right _ hg) le_rfl
  · intro p l hp hl
    obtain ⟨t,hw,x,y,hx,hy,he⟩ := ht p l hp (by nlinarith)
    have h := Nat.mul_le_mul_right (2^p) hg
    exact ⟨t,hw.trans h,x,y,hx.mono h,hy.mono h,he⟩

end UnitaryQFT.Dyadic
