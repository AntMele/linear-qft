import HexagonV2.Factorial.Slots

/-!
# A pair of successive samples

The older slot supplies both left endpoints. Its successor also determines
which of the two order tests to enforce. This same comparison applies
within a row and across a boundary between consecutive ranks.
-/

noncomputable section
namespace HexagonV2.Factorial
open LinearQFT Finset UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical

variable {p m j k J L n g : ℕ}

open LinearQFT.Circuit HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Scan
variable {A B I : Type} [Reg A] [Reg B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
  {c q b d s t u w h H : ℕ}

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

def acceptPair (z : (Bool × Bool) × Bool × Bool) : Bool :=
  (!z.1.1 || z.2.1) && (!z.1.2 || !z.2.2)

def acceptSingle (z : Bool × Bool × Bool) : Bool := !z.1 || (z.2.1 && z.2.2)

theorem point_cost (p : ℕ) :
    Computes (point (p:=p)) (60*p+20) 27 := by
  have ha := (Pick.fst (Bool × Bool) (Word p)).compute.onFirst (Sample p)
  have hk := (Pick.fst (Word (5*p)) (Word p × Word p)).compute.onSecond (Status p)
  have hs := ((Pick.fst (Word p) (Word p)).compute.onSecond (Word (5*p))).onSecond (Status p)
  apply (ha.fork (hk.fork hs)).mono
  · simp only [width_prod, width_bool, width_word]
    omega
  · omega

theorem single_cost (hc : Compares c) (hb : Computes acceptSingle b b) (p : ℕ) :
    Computes (single (p:=p)) ((2*c+b+60)*(p+1)) ((2*c+b+60)*(p+1)) := by
  have ha := ((Pick.snd Bool Bool).compute.onFirst (Word p)).onFirst (Sample p)
  have hj := (Pick.snd (Bool × Bool) (Word p)).compute.onFirst (Sample p)
  have hs := ((Pick.fst (Word p) (Word p)).compute.onSecond (Word (5*p))).onSecond (Status p)
  have hz := ((Pick.snd (Word p) (Word p)).compute.onSecond (Word (5*p))).onSecond (Status p)
  have he := (ha.fork (((hs.fork hj).seq (hc p)).fork ((hz.fork hs).seq (hc p)))).seq hb
  apply (he.mono ?_ ?_).change
  · intro x
    cases h : x.1.1.2 <;> simp [single, acceptSingle, h]
  · simp only [width_bool, width_word]
    ring_nf
    omega
  · ring_nf
    omega

theorem checkPair_cost (hc : Compares c) (hb : Computes acceptPair b b) (p : ℕ) :
    Computes (checkPair (p:=p)) ((6*c+b+200)*(p+1)) ((6*c+b+200)*(p+1)) := by
  have ha := (Pick.fst (Bool × Bool) (Word (5*p) × Word p)).compute.onSecond (Endpoint p)
  have hk := (Pick.fst (Word (5*p)) (Word p)).compute.onSecond (Bool × Bool)
  have hs := (Pick.snd (Word (5*p)) (Word p)).compute.onSecond (Bool × Bool)
  have ht := (hk.tensor hk).seq (hc (5*p))
  have hr := ((hs.tensor hs).input (Wiring.comm (Endpoint p) (Endpoint p))).seq (hc p)
  have he := (ha.fork (ht.fork hr)).seq hb
  apply (he.mono ?_ ?_).change
  · intro z
    apply Bool.eq_iff_iff.mpr
    simp [checkPair, acceptPair, imp_iff_not_or]
  · simp only [width_bool, width_word, width_prod]
    ring_nf
    omega
  · rw [max_self]
    ring_nf
    omega

theorem connects_cost (hc : Compares c) (hb : Computes acceptPair b b) (p : ℕ) :
    Computes (connects (p:=p)) ((6*c+b+330)*(p+1)) ((6*c+b+330)*(p+1)) := by
  have he := ((point_cost p).tensor (point_cost p)).seq (checkPair_cost hc hb p)
  apply he.mono
  · ring_nf; omega
  · rw [max_self]; ring_nf; omega

theorem link_cost :
    ∃ c : ℕ, ∀ p : ℕ, Computes (link (p:=p)) (c*(p+1)) (c*(p+1)) := by
  obtain ⟨c,hc⟩ := compares_cost
  obtain ⟨b,hb⟩ := Local.boolean acceptPair
  refine ⟨6*c+b+330,fun p => ?_⟩
  have hl := (Pick.snd (Endpoint p) (Endpoint p)).compute
  have hr := (Pick.fst (Endpoint p) (Endpoint p)).compute
  apply ((hl.tensor hr).seq (checkPair_cost hc hb p)).mono
  · simp only [Endpoint, width_prod, width_bool, width_word]
    ring_nf
    omega
  · rw [max_self]; ring_nf; omega

end HexagonV2.Factorial
