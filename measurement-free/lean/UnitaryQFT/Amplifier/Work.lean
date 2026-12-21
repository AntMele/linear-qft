import UnitaryQFT.Amplifier.Finish
import UnitaryQFT.Classical.DyadicRun

/-! Bit accounting for the last calibration. As in the scan, a record visit allows 32 elementary index operations at 32 bits of work per bit. A digit of long division has a fixed cost because the remainder fits in 22 bits. -/
namespace UnitaryQFT.Preprocessing.Amplifier
open LinearQFT LinearQFT.Circuit Matrix Listing Listing.Control

open Exact.Run
variable {P K G k d A : ℕ}

def records (s : Source P) : ℕ :=
  let v := s.workBits + space P
  let input := s.gates.length
  let signed := (scaleList P).length
  let together := (scaled P s.workBits P s.gates).length
  let flips := (reflectList P v true).length + (reflectList P v false).length
  let output := (finish s).gates.length
  2*P + 2*v + 3 + input + 8*signed + 4*together + 8*flips + 4*output

/-- Two passes over the division bits, one each for the table and
the comparator. The other passes visit the generated gate lists. -/
def work (s : Source P) :=
  let D := digits (P + (finish s).workBits + 2)
  2*P*1024 + records s * (1024*D)

def allowance (G : ℕ) := (50000*G+100000)*1024*(2*G+12) + 2048

theorem records_bound {s : Source P} (hp : 0 < P) (h : Raw s G k) :
    records s ≤ (50000*G+100000)*P := by
  have hs := scale_size P
  have ht := scaled_size P s.workBits P s.gates
  have hb := finish_size s
  have hu := reflect_size P (s.workBits + space P) true
  have hv := reflect_size P (s.workBits + space P) false
  have hw := h.1
  have hg := h.2.1
  have ha : space P = 2*P+1 := by unfold space;omega
  dsimp only [records]
  rw [add_mul,mul_assoc]
  omega

theorem work_bound {s : Source P} (hp : 0 < P) (h : Raw s G k) :
    work s ≤ allowance G * (P * digits P) := by
  have hd : P + (finish s).workBits + 2 ≤ (2*G+11)*P := by
    have := h.1
    rw [finish_width,add_mul,mul_assoc]
    omega
  have h₁ := Nat.mul_le_mul (records_bound hp h) (Nat.mul_le_mul_left 1024 (digits_scale hp hd))
  have h₂ : 2*P*1024 ≤ 2048*(P*digits P) := by
    have := Nat.le_mul_of_pos_right P (digits_pos hp)
    omega
  exact (Nat.add_le_add h₂ h₁).trans_eq (by unfold allowance;ring)

def finalize (s : Charged (Source P)) : Charged (Source P) :=
  ⟨finish s.out, s.cost + work s.out⟩

abbrev Program := ∀ P : ℕ, Charged (Source P)

def Prepared (f : Program) (K G A d : ℕ) : Prop :=
  ∀ P k : ℕ, (∃ p : ℕ, P = 2^p) → K*(k+1) ≤ P →
    Raw (f P).out G k ∧ (f P).cost ≤ A*quasi d P

theorem Prepared.short {f : Program} (h : Prepared f K G A d) (hk : 0 < K) (hd : 1 ≤ d) :
    ShortGenerator (fun P => (finalize (f P)).out) (7*K) (factorG G) ∧
    ∀ P : ℕ, (∃ p : ℕ, P = 2^p) → 7*K ≤ P →
      (finalize (f P)).cost ≤ (A + allowance G)*quasi d P := by
  have hr : RawGenerator (fun P => (f P).out) K G := fun P k hp hs => (h P k hp hs).1
  refine ⟨hr.shorten hk,fun P hp hs => ?_⟩
  have hp' : 0 < P := by omega
  obtain ⟨hh,hc⟩ := h P 0 hp (by omega)
  rw [add_mul]
  exact Nat.add_le_add hc ((Amplifier.work_bound hp' hh).trans
    (Nat.mul_le_mul_left _ (quasi_raise hd hp')))

end UnitaryQFT.Preprocessing.Amplifier
