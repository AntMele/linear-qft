import HexagonV2.Lookup.Rank
import HexagonV2.Transport.Labels

/-!
# The labels of ranked copies

A copy is identified by its block number and rank. Every such label
occurs at most once. Giving the copies arbitrary payloads preserves
the number of copies assigned to each block.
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

abbrev Tags (q p n : ℕ) := Transport.Labels (2^q) n p

def ticket (z : Option (Word p × Fin (2^q))) (a : A) : Cell (Word q × Word p × A) :=
  match z with
  | none => (false,zeros _)
  | some (r,i) => (true,label i,r,a)

def assigned (z : Tags q p n) (a : Fin n → A) : Tagged q p A n :=
  fun i => ticket (z i) (a i)

def coinsFor (z : Tags q p n) (A : Type) [Reg A] := fun i => pin (z i).isSome A

omit [Fintype A] [DecidableEq A] in
theorem ticket_inj {i j : Option (Word p × Fin (2^q))} {x y : A}
    (h : (markedKey rankKey (ticket i x)).val = (markedKey rankKey (ticket j y)).val) :
    i = j := by
  have he := (joinEquiv 1 (q+p)).injective
    (a₁:=(blankTag (ticket i x).1,rankKey (ticket i x).2))
    (a₂:=(blankTag (ticket j y).1,rankKey (ticket j y).2))
    ((ZMod.val_injective _) h)
  obtain ⟨hb,hr⟩ := Prod.mk.inj he
  rcases i with _|⟨r,i⟩ <;> rcases j with _|⟨s,j⟩
  · rfl
  · exact False.elim ((by decide : (1 : Word 1) ≠ 0) hb)
  · exact False.elim ((by decide : (0 : Word 1) ≠ 1) hb)
  · have hh : (label i,r) = (label j,s) := (joinEquiv q p).injective hr
    obtain ⟨hi,rfl⟩ := Prod.mk.inj hh
    have hij := congrArg address hi
    rw [address_label,address_label] at hij
    rw [hij]

omit [Fintype A] [DecidableEq A] in
theorem assigned_clean (z : Tags q p n) (a : Fin n → A) : Canonical (assigned z a) := by
  intro i
  cases h : z i <;> simp [assigned,ticket,h]

omit [Fintype A] [DecidableEq A] in
theorem assigned_same (z : Tags q p n) (a b : Fin n → A) :
    Same (assigned z a) (assigned z b) := by
  intro i
  cases h : z i <;> simp [assigned,ticket,h]

omit [Fintype A] [DecidableEq A] in
theorem assigned_keys (z : Tags q p n) (a b : Fin n → A) (i : Fin n) :
    markedKey rankKey (trim (assigned z a) i) = markedKey rankKey (trim (assigned z b) i) := by
  rw [trim_fixed _ (assigned_clean _ _),trim_fixed _ (assigned_clean _ _)]
  cases h : z i <;> simp [assigned,ticket,h,rankKey,markedKey]

variable {v : Transport.Counts (2^q) p} {z : Tags q p n}

theorem unique_label (h : Transport.Requested v z)
    {i j : Fin n} {u : Word p × Fin (2^q)} (hi : z i = some u) (hj : z j = some u) : i = j := by
  let W := univ.filter (fun k => z k = some u)
  have hi' : i ∈ W := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hj' : j ∈ W := mem_filter.mpr ⟨mem_univ _,hj⟩
  have hw : W.card ≤ 1 := (h.count u.1 u.2).trans_le (by split <;> omega)
  exact Finset.card_le_one.mp hw i hi' j hj'

omit [Fintype A] [DecidableEq A] in
theorem assigned_tally (h : Transport.Requested v z) (a : Fin n → A) :
    tally (assigned z a) = fun i => (v i).val := by
  funext i
  let f := fun t : Word p × Fin (2^q) => if i=t.2 then 1 else (0:ℕ)
  calc
    _ = ∑ j, ((z j).map f).getD 0 := by
      unfold tally weight
      refine sum_congr rfl fun j _ => ?_
      cases hw : z j <;> simp [f,assigned,ticket,hw]
    _ = _ := by
      rw [h f,sum_eq_single_of_mem i (mem_univ i)]
      · simp [f]
      · intro j _ hj; simp [f,hj.symm]

omit [Fintype A] [DecidableEq A] in
theorem assigned_count (h : Transport.Requested v z) (a : Fin n → A) :
    population (assigned z a) = Transport.total v := by
  rw [← tally_sum,assigned_tally h]
  rfl

omit [Fintype A] [DecidableEq A] in
theorem coins_price (h : Transport.Requested v z) (A : Type) [Reg A] :
    price (coinsFor z A) = Transport.total v * width A := by
  rw [← assigned_count h (fun _ => zeros A),price_array,population,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  cases hi : z i <;> simp [coinsFor,price_pin,assigned,ticket,hi]

end HexagonV2.Lookup
