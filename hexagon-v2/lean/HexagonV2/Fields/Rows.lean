import HexagonV2.Fields.Base

/-!
# Broadcasting a group address to all the slots in its row

The two activity flags come from the same interval tests as the
factorial sampler. The header for each row also carries the address
required by the slot queries.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open HexagonV2.Lookup HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s r l e j : ℕ}
  {A B : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B]

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

private def slotInfo (i : Fin H) (z : Meta p) : Factorial.Status p :=
  ((useAt z i,decide (filler z.2.2 i)),z.2.1)

private theorem info_cost (hc : Factorial.Compares c) (hh : h ≤ p) (i : Fin (2^h)) :
    Computes (slotInfo (p:=p) i) ((4*c+180)*(p+1)) ((4*c+180)*(p+1)) := by
  have hs := (Factorial.status_cost hc hh i).seq (Pick.fst (Bool×Bool) (Word p)).compute
  have hb := (hs.onSecond (Word p)).onSecond Bool
  have hi := (Pick.fst (Word p) (Header p)).compute.onSecond Bool
  apply (hb.fork hi).mono
  · simp only [width_prod,width_word,width_bool]
    ring_nf
    omega
  · ring_nf
    omega

private theorem row_cost (hc : Factorial.Compares c) (hh : h ≤ p) :
    Computes (fun z : Meta p => fun j : Fin (2^h) => slotInfo j z)
      ((80*c+4000)*(2^h*(p+1))) ((80*c+4000)*(p+1)) := by
  have he := (Transport.fan (Fin (2^h)) (Meta p)).seq
    (Computes.array (F:=fun j a => slotInfo j a) (info_cost hc hh))
  have hl : Nat.clog 2 (2^h) ≤ h := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr le_rfl
  have hh' : p ≤ 2^h*p := le_mul_of_one_le_left (Nat.zero_le p) (one_le_pow₀ (by decide))
  have hx : 1 ≤ 2^h := one_le_pow₀ (by decide)
  apply he.mono
  · simp only [Meta,Header,Factorial.Status,Fintype.card_fin,width_prod,width_word,width_bool]
    ring_nf at hh' ⊢
    omega
  · rw [Fintype.card_fin]
    ring_nf
    omega

theorem fields_cost :
    ∃ c : ℕ, ∀ {p h n : ℕ}, h ≤ p →
      Computes (fields (n:=n) (H:=2^h) (p:=p)) (c*(n*2^h*(p+1))) (c*(p+1)) := by
  obtain ⟨c,hc⟩ := Factorial.compares_cost
  refine ⟨80*c+4100,?_⟩
  intro p h n hh
  have ha := ((row_cost hc hh).rows (Fin n)).tensor (Computes.copy (Sheet n (2^h) (Label p)))
  have hb := (split_layout (Fin n) (Fin (2^h) → Factorial.Status p) (Fin (2^h) → Label p)).symm
  have hd := (split_layout (Fin (2^h)) (Factorial.Status p) (Label p)).symm.trans
    (Wiring.array (I:=Fin (2^h)) (Wiring.assoc (Bool×Bool) (Word p) (Label p)))
  have he := ha.output (hb.trans (Wiring.array (I:=Fin n) hd))
  apply he.mono
  · simp only [Sheet,Label,Item,width_prod,width_array,Fintype.card_fin,width_word,width_bool]
    ring_nf
    omega
  · apply max_le <;> ring_nf <;> omega

end HexagonV2.Ports
