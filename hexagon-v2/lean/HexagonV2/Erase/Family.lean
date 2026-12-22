import HexagonV2.Erase.Complete
import HexagonV2.Checks.Seeds

/-!
# Short transforms at the widths used by the overlapping circuit

A logarithmic word width q and K comparable to P/q suffice for error
exponential in P. Both the word workspace and its gate list have length
at most a fixed multiple of q. The code acts on at most O(K) words.
-/

noncomputable section
namespace HexagonV2.Erase
open HexagonV2.Checks HexagonV2.Twice LinearQFT UnitaryQFT Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {A B W : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype W] [DecidableEq W] {η : ℝ}

variable {I : Type} [Fintype I] [DecidableEq I] {s : ℕ}


open HexagonV2.Simulation UnitaryQFT.Preprocessing

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

structure Ingredients (I : Type) [Fintype I] (s : ℕ) where
  J : Type
  [finite : Fintype J]
  [decide : DecidableEq J]
  E : Matrix J I ℤ
  threshold : ℕ
  a : ℕ
  gates : List (Gate (s+a))

attribute [instance] Ingredients.finite Ingredients.decide

def Ingredients.device (p : Ingredients I s) (r : ℕ) : Device (ListWord I s) :=
  let U := wordUnit p.gates
  implement (fromProbes p.E p.threshold (0:Word p.a) U) (0:Word p.a) U r

def Ingredients.budget (p : Ingredients I s) (q C : ℕ) : Prop :=
  Fintype.card p.J ≤ C * Fintype.card I ∧
  HexagonV2.Network.Certificate p.E C ∧ p.a ≤ C*q ∧ p.gates.length ≤ C*q

private theorem scale_tests {q C K r : ℕ} (hc : 0 < C) (hq : 0 < q)
    (hk : 0 < K) (hn : K ≤ 2^q) (hr : r ≤ 8*q*K) :
    let ℓ := 60*C*q
    C ≤ ℓ ∧ 4*K ≤ 2^ℓ ∧ 4*r+22 ≤ ℓ*K/C := by
  have he : C ≤ C*q := Nat.le_mul_of_pos_right _ hq
  have hq' : q ≤ C*q := Nat.le_mul_of_pos_left _ hc
  rw [show 60*C*q = 60*(C*q) by ring]
  refine ⟨by omega,?_,(Nat.le_div_iff_mul_le hc).mpr ?_⟩
  · calc
      _ ≤ 4*2^q := by gcongr
      _ = 2^(2+q) := by rw [pow_add]; rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  · have hh : 0 < q*K := Nat.mul_pos hq hk
    rw [show 60*(C*q)*K = (60*(q*K))*C by ring]
    apply Nat.mul_le_mul_right
    nlinarith

/-- The same ingredients support any lower requested precision.
We keep the seed estimate explicitly for the Fourier reader. -/
theorem short_ingredients :
    ∃ c : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r : ℕ), 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q →
      r ≤ 8*q*Fintype.card I →
      ∃ p : Ingredients I s, p.budget q c ∧
        (∃ ℓ : ℕ, 4*Fintype.card I ≤ 2^ℓ ∧
          Near (wordUnit p.gates * init (Word s) (0 : Word p.a))
            (init _ (0 : Word p.a) * qft s) (1/2^ℓ/2)) ∧
        ∀ j ≤ 2*r+7, (phaseDevice (fromProbes p.E p.threshold (0 : Word p.a)
          (wordUnit p.gates)) 0 (wordUnit p.gates) j).implements (productPhase I s) (1/2^j) := by
  obtain ⟨C,hC,h⟩ := check_family
  obtain ⟨c,hc⟩ := word_tests
  let L := C+c*(2+60*C)
  refine ⟨L,?_⟩
  intro I _ _ _ q s r hs hq hn hr
  have hL : C ≤ L := by unfold L; omega
  obtain ⟨J,f,d,E,t,hj,hb,ha⟩ := h I
  let ℓ := 60*C*q
  obtain ⟨he,hk,hm⟩ := scale_tests hC (by omega : 0 < q) Fintype.card_pos hn hr
  obtain ⟨a,gs,hw,hg,_,hu⟩ := hc s ℓ hs
  have hi := wordUnit_iso gs
  have hp := (ha s ℓ he _ 0 _ hi hu).1
  have ht := fromProbes_sound hi (by positivity) hp
  have hl : c*(s+ℓ) ≤ L*q := by
    calc
      _ ≤ c*(2*q+ℓ) := Nat.mul_le_mul_left _ (Nat.add_le_add_right hq _)
      _ = c*(2+60*C)*q := by unfold ℓ; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  refine ⟨⟨J,E,t,a,gs⟩,⟨hj.trans (Nat.mul_le_mul_right _ hL),hb.mono hL,hw.trans hl,hg.trans hl⟩,?_⟩
  refine ⟨⟨ℓ,hk,hu⟩,fun j hj => ?_⟩
  exact phaseDevice_correct ht hi hu hk (by unfold ℓ; omega)

theorem short_transforms :
    ∃ c : ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I]
      (q s r : ℕ), 0 < s → s ≤ 2*q → Fintype.card I ≤ 2^q →
      r ≤ 8*q*Fintype.card I →
      ∃ p : Ingredients I s, p.budget q c ∧
        (p.device r).implements (transform I s) (1/2^r) ∧
        Process.diamond (p.device r).channel (Process.single (transform I s)) ≤ 2*(1/2^r) := by
  obtain ⟨C,h⟩ := short_ingredients
  refine ⟨C,?_⟩
  intro I _ _ _ q s r hs hq hn hr
  obtain ⟨p,hp,⟨ℓ,hk,hu⟩,ha⟩ := h I q s r hs hq hn hr
  have he : (p.device r).implements (transform I s) (1/2^r) :=
    withPhases_correct (wordUnit_iso p.gates) hu hk (ha (2*r+7) le_rfl)
  exact ⟨p,hp,he,Device.diamond he⟩

end HexagonV2.Erase
