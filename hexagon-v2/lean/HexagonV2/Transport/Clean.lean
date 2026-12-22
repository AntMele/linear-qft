import HexagonV2.Transport.Sparse
import HexagonV2.Lookup.Mux

/-!
# Clearing inactive payloads

One initial conditional copy suffices. Every later uncharged source
can then be shown to carry zeros on a valid computation.
-/

noncomputable section
namespace HexagonV2.Transport
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Compact
open HexagonV2.Physical HexagonV2.Marks

variable {A B D I J : Type} [Reg A] [Reg B] [Reg D]
  [Fintype A] [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq D]
  [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

open HexagonV2.Lookup

abbrev Source (m p : ℕ) (A : Type) := Counts m p × (Fin m → A)

def live (x : Counts m p) : Marks m := fun i => decide (1 ≤ (x i).val)

def dark (x : Marks m) (y : Fin m → A) (i : Fin m) : A := if x i then y i else zeros A

omit [Fintype A] [DecidableEq A] in
theorem dark_blank (x : Marks m) (y : Fin m → A) : Blank x (dark x y) :=
  fun i hi => by simp [dark,hi]

omit [Fintype A] [DecidableEq A] in
theorem Packed.dark {x : Marks m} {sel : Fin n → Option (Fin m)}
    (h : Packed x sel) (y : Fin m → A) : rows sel (Transport.dark x y) = rows sel y := by
  refine Prod.ext rfl (funext fun j => ?_)
  cases e : sel j with
  | none => simp [rows,e]
  | some i => simp [rows,e,Transport.dark,h.source e]

omit [Fintype A] [DecidableEq A] in
theorem Requested.dark {x : Counts m p} {v : Labels m n p}
    (h : Requested x v) (y : Fin m → A) :
    ranked v (Transport.dark (live x) y) = ranked v y := by
  refine Prod.ext rfl (funext fun j => ?_)
  cases e : v j with
  | none => simp [ranked,rows,e]
  | some z =>
    have hh := h.count z.1 z.2
    have hp : 0 < (univ.filter fun t => v t = some (z.1,z.2)).card :=
      card_pos.mpr ⟨j,by simp [e]⟩
    rw [hh] at hp
    have he : z.1.val < (x z.2).val := by split at hp <;> omega
    have hl : live x z.2 = true := decide_eq_true (by omega)
    simp [ranked,rows,e,Transport.dark,hl]

def cleanRows (z : Replicate.Rows m A) : Replicate.Rows m A :=
  (z.1,dark z.1 z.2)

def cleanSource (z : Source m p A) : Source m p A :=
  (z.1,dark (live z.1) z.2)

theorem clean_rows_cost (hk : Mux c) (A : Type) [Reg A] [Fintype A] [DecidableEq A]
    {L : ℕ} (hm : m ≤ L) (u : ℕ) :
    Computes (cleanRows (m:=m) (A:=A)) (span L u (width A) (c+30)) (time (c+30) u (width A)) := by
  have hh := (Pick.fst (Marks m) (Fin m → A)).compute
  have ht := ((keep_cost hk A).rows (Fin m)).input (split_layout _ _ _).symm
  have he := hh.fork ht
  simp only [Marks,width_array,Fintype.card_fin,width_bool] at he
  refine he.mono ?_ ?_
  · apply (le_trans _ (Nat.mul_le_mul_right (width A+u+1) (Nat.mul_le_mul_left (c+30) hm)))
    ring_nf
    omega
  · unfold time
    ring_nf
    omega

def Threshold (c : ℕ) : Prop := ∀ p t : ℕ,
    Computes (fun x : Word p => decide (t ≤ x.val)) (c*(p+1)) (fans p c)

theorem clean_source_cost (hk : Mux c) (ht : Threshold a) (A : Type)
    [Reg A] [Fintype A] [DecidableEq A] (p : ℕ) {L : ℕ} (hm : m ≤ L) (u : ℕ) :
    Computes (cleanSource (m:=m) (p:=p) (A:=A))
      (span L u (p+width A) (c+a+60)) (time (c+a+60) u (p+width A)) := by
  have hv := ((ht p 1).rows (Fin m)).tensor (Computes.copy (Fin m → A))
  have hh := (Pick.fst (Counts m p) (Fin m → A)).compute
  have he := hh.fork (hv.seq (((keep_cost hk A).rows (Fin m)).input (split_layout _ _ _).symm))
  simp only [Counts,width_array,width_word,Fintype.card_fin] at he
  refine he.mono ?_ ?_
  · apply (le_trans _ (Nat.mul_le_mul_right (p+width A+u+1) (Nat.mul_le_mul_left (c+a+60) hm)))
    ring_nf
    omega
  · have h₁ := Nat.mul_le_mul_left a
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_right p (width A))) 1)
    have h₂ := Nat.mul_le_mul_left (c+20)
      (Nat.add_le_add_right (Nat.clog_mono_right 2 (Nat.le_add_left (width A) p)) 1)
    unfold fans time
    ring_nf at h₁ h₂ ⊢
    omega

end HexagonV2.Transport
