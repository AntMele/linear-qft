import HexagonV2.Factorial.Row
import HexagonV2.Transport.Degree

/-!
# Computing the active positions

With a power of two slots per row, adjoining the local index to the
rank gives the absolute position. Both counts are widened before the
comparison so that a large rank never wraps around.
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

def Compares (c : ℕ) := ∀ w, Computes
  (fun z : Word w × Word w => decide (z.1.val < z.2.val)) (c*(w+1)) (c*(w+1))

theorem compares_cost : ∃ c : ℕ, Compares c := by
  obtain ⟨c,hc⟩ := comparison_layer
  exact ⟨c,fun w => (hc w Prod.fst).mono le_rfl
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (round_length w).2 _))⟩

private theorem index_cost (p h : ℕ) (i : Fin (2^h)) :
    Computes (fun a : Header p => joinWord a.2.2 (i.val:Word h)) (10*p+9*h) 18 := by
  have hr := (Pick.snd (Word p) (Word p)).compute.onSecond (Word p)
  have he := (hr.fork (Computes.const (Header p) (i.val:Word h))).output (Wiring.join p h)
  exact he.mono (by simp only [width_word]; omega) (by omega)

private theorem active_cost (hc : Compares c) (hh : h ≤ p) (i : Fin (2^h))
    {f : Header p → Word p} (hf : Computes f (10*p) 9) :
    Computes (fun a => decide (position a i < (f a).val))
      ((2*c+60)*(p+1)) ((2*c+60)*(p+1)) := by
  have hw := hf.seq (pick_widen (p+h) p).compute
  have he := ((index_cost p h i).fork hw).seq (hc (p+h))
  apply (he.mono ?_ ?_).change
  · intro a
    simp [position, widened _ (Nat.le_add_right p h), ZMod.val_natCast_of_lt i.isLt]
  · have hs := Nat.mul_le_mul_left c hh
    simp only [width_word]
    ring_nf at hs ⊢
    omega
  · have hs := Nat.mul_le_mul_left c hh
    ring_nf at hs ⊢
    omega

theorem status_cost (hc : Compares c) (hh : h ≤ p) (i : Fin (2^h)) :
    Computes (fun a : Header p => status a i) ((4*c+140)*(p+1)) ((4*c+140)*(p+1)) := by
  have hp := (Pick.fst (Word p) (Word p × Word p)).compute
  have hf := (Pick.fst (Word p) (Word p)).compute.onSecond (Word p)
  rw [width_word] at hp hf
  have he := ((active_cost hc hh i hp).fork (active_cost hc hh i hf)).fork hp
  apply (he.mono ?_ ?_).change
  · intro a
    refine Prod.ext (Prod.ext (Bool.eq_iff_iff.mpr ?_) (Bool.eq_iff_iff.mpr ?_)) rfl <;>
      simp only [status, primary, filler, decide_eq_true_eq]
  · ring_nf; omega
  · ring_nf; omega

private theorem all_status_cost (hc : Compares c) (hh : h ≤ p) :
    Computes (fun a : Header p => fun i : Fin (2^h) => status a i)
      ((80*c+3000)*(2^h*(p+1))) ((80*c+3000)*(p+1)) := by
  have he := (Transport.fan (Fin (2^h)) (Header p)).seq
    (Computes.array (F:=fun i a => status a i) (status_cost hc hh))
  have hl : Nat.clog 2 (2^h) ≤ h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
  have hh' : p ≤ 2^h*p := le_mul_of_one_le_left (Nat.zero_le p) (one_le_pow₀ (by decide))
  apply he.mono
  · simp only [Fintype.card_fin, Header, Status, width_prod, width_bool, width_word]
    ring_nf at hh' ⊢
    omega
  · rw [Fintype.card_fin]
    ring_nf
    omega

def samples (p H : ℕ) : Draws p H ≃ (Fin H → Sample p) :=
  ((Equiv.refl _).prodCongr (splitRows (Fin H) (Word p) (Word p)).symm).trans
    (splitRows _ _ _).symm

theorem samples_layout (p H : ℕ) : Wiring (samples p H) :=
  ((Wiring.refl _).prod (split_layout _ _ _).symm).trans (split_layout _ _ _).symm

theorem slot_cost (hc : Compares c) (hh : h ≤ p) :
    Computes (slot (p:=p) (H:=2^h)) ((80*c+3100)*(2^h*(p+1))) ((80*c+3100)*(p+1)) := by
  have hs := (Computes.copy (Draws p (2^h))).output (samples_layout p (2^h))
  have ht := ((all_status_cost hc hh).tensor hs).output (split_layout _ _ _).symm
  apply ht.mono
  · simp only [Draws, width_prod, width_array, width_word, Fintype.card_fin]
    ring_nf
    omega
  · apply max_le <;> ring_nf <;> omega

end HexagonV2.Factorial
