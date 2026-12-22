import HexagonV2.Lookup.Tickets

/-!
# Matching the requests

Sort the requests by block and the copies by block and rank.
Agreement after deleting the ranks determines both the multiplicities
and the payload of every live copy. No payload bit of a blank copy
is constrained.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- Run the mathematical sort with zero payloads to fix the
permutation used in the uniqueness proof. This permutation is never
computed by the verifier. -/
def ordering (S : RankSort A q p n u c) (z : Tags q p n) : Equiv.Perm (Fin n) :=
  Classical.choose (S.perm (assigned z (fun _ => zeros A)))

omit [Fintype A] in
theorem ordering_spec (S : RankSort A q p n u c) (z : Tags q p n) (i : Fin n) :
    S.sorted (assigned z (fun _ => zeros A)) i =
      assigned z (fun _ => zeros A) (ordering S z i) := by
  have he := Classical.choose_spec (S.perm (assigned z (fun _ => zeros A))) i
  exact he.trans (congrFun (trim_fixed _ (assigned_clean z (fun _ => zeros A))) _)

omit [Fintype A] in
theorem sorted_assigned (S : RankSort A q p n u c) {v : Transport.Counts (2^q) p}
    {z : Tags q p n} (h : Transport.Requested v z) (a : Fin n → A) (i : Fin n) :
    S.sorted (assigned z a) i = assigned z a (ordering S z i) := by
  obtain ⟨e,he⟩ := S.perm (assigned z a)
  rw [trim_fixed _ (assigned_clean _ _)] at he
  have hh := congrFun (sorted_keys_eq S _ _ (assigned_keys z a (fun _ => zeros A))) i
  simp only [countKey,he,ordering_spec] at hh
  have hz : z (e i) = z (ordering S z i) := ticket_inj hh
  rw [he]
  cases hi : z (ordering S z i) with
  | none => simp [assigned,hz,hi,ticket]
  | some t => rw [unique_label h (hz.trans hi) hi]

def assign (S : RankSort A q p n u c) (x : Requests q A n) (z : Tags q p n) : Fin n → A :=
  fun i => (x ((ordering S z).symm i)).2.2

omit [Fintype A] [DecidableEq A] in
theorem ticket_eq {l : Option (Word p × Fin (2^q))} {a : A} {x : Cell (Word q × A)}
    (hx : x.1 = false → x.2 = zeros _) (hc : code (strip (ticket l a)) = code x)
    (ha : l.isSome = true → a = x.2.2) : strip (ticket l a) = x := by
  obtain ⟨b,i,y⟩ := x
  have hi := ZMod.val_lt i
  cases b <;> rcases l with _|⟨r,j⟩
  · have hxy : (i,y) = zeros _ := hx rfl
    exact Prod.ext rfl (by simpa only [strip,ticket,zeros_prod] using hxy.symm)
  · simp [code,strip,ticket] at hc
    exact False.elim (j.isLt.ne hc)
  · simp [code,strip,ticket] at hc
    exact False.elim (hi.ne hc.symm)
  · simp only [code,strip,ticket,if_true] at hc
    exact Prod.ext rfl (Prod.ext ((ZMod.val_injective _) hc) (ha rfl))

omit [Fintype A] in
theorem match_rows (S : RankSort A q p n u c) {v : Transport.Counts (2^q) p}
    {z : Tags q p n} (h : Transport.Requested v z) (x : Requests q A n)
    (hx : Canonical x) (hs : Monotone (code ∘ x)) (a : Fin n → A) :
    strip ∘ S.sorted (assigned z a) = x ↔
      (fun i => (v i).val) = tally x ∧ Fits (coinsFor z A) (assign S x z) a := by
  have ht : tally (strip ∘ S.sorted (assigned z a)) = fun i => (v i).val :=
    (rank_tally S _).trans (assigned_tally h a)
  constructor
  · intro he
    refine ⟨by rw [← he,ht],fits_array.mpr fun i => fits_pin.mpr ?_⟩
    intro hi
    have hh := congrFun he ((ordering S z).symm i)
    simp only [Function.comp_apply,sorted_assigned S h,Equiv.apply_symm_apply] at hh
    change (z i).isSome = true at hi
    cases hz : z i with
    | none => simp [hz] at hi
    | some t =>
      apply_fun (fun x => x.2.2) at hh
      simpa only [assigned,hz,ticket,strip,assign] using hh
  · rintro ⟨hv,ha⟩
    have he := code_ext (rank_order S (assigned z a)) hs (ht.trans hv)
    funext j
    have hc := congrFun he j
    simp only [Function.comp_apply,sorted_assigned S h] at hc ⊢
    apply ticket_eq (hx j) hc
    intro hj
    have hh := fits_pin.mp (fits_array.mp ha (ordering S z j)) hj
    simpa only [assign,Equiv.symm_apply_apply] using hh

end HexagonV2.Lookup
