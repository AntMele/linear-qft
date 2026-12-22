import HexagonV2.Lookup.Sort

/-!
# Counting requests to each table block

A request contributes to exactly one block count. Consequently the
count vector determines the list of block numbers after sorting,
including the positions occupied by blanks.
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

/-- Two ordered lists are equal if every strict initial interval has
the same number of entries. The largest value can denote a blank. -/
theorem ordered_ext {v w : Fin n → ℕ} (hv : Monotone v) (hw : Monotone w)
    (bv : ∀ i, v i ≤ m) (bw : ∀ i, w i ≤ m)
    (he : ∀ t < m, (∑ i, if v i ≤ t then 1 else 0) = ∑ i, if w i ≤ t then 1 else 0) :
    v = w := by
  have hh {f g : Fin n → ℕ} (hf : Monotone f) (hg : Monotone g)
      (bg : ∀ i, g i ≤ m)
      (hc : ∀ t < m, (∑ i, if f i ≤ t then 1 else 0) = ∑ i, if g i ≤ t then 1 else 0)
      (j : Fin n) : g j ≤ f j := by
    by_contra! h
    have hu := hc (f j) (h.trans_le (bg j))
    apply hu.symm.not_lt
    apply Finset.sum_lt_sum
    · intro i _
      by_cases hi : g i ≤ f j
      · have hij : i ≤ j := le_of_not_gt fun hji => h.not_ge ((hg hji.le).trans hi)
        simp [hi,hf hij]
      · simp [hi]
    · exact ⟨j,mem_univ _,by simp [h.not_ge]⟩
  exact funext fun j => le_antisymm (hh hw hv bv (fun t ht => (he t ht).symm) j) (hh hv hw bw he j)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem perm_sum {x y : Fin n → A} (h : Permutes x y) (f : A → ℕ) :
    (∑ i, f (y i)) = ∑ i, f (x i) := by
  obtain ⟨e,he⟩ := h
  exact Fintype.sum_equiv e _ _ fun i => by rw [he]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem perm_all {x y : Fin n → A} (h : Permutes x y) (f : A → Prop) :
    (∀ i, f (y i)) ↔ ∀ i, f (x i) := by
  obtain ⟨e,he⟩ := h
  simp only [he]
  exact ⟨fun h i => by obtain ⟨j,rfl⟩ := e.surjective i; exact h j,fun h i => h (e i)⟩

abbrev Requests (q : ℕ) (A : Type) (n : ℕ) := Table (Word q × A) n

def address (x : Word q) : Fin (2^q) := ⟨x.val,ZMod.val_lt x⟩

def label (i : Fin (2^q)) : Word q := i.val

@[simp] theorem label_val (i : Fin (2^q)) : (label i).val = i.val := by
  rw [label,ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt]

@[simp] theorem address_label (i : Fin (2^q)) : address (label i) = i := Fin.ext (label_val i)

@[simp] theorem label_address (x : Word q) : label (address x) = x := ZMod.natCast_zmod_val _

def code (x : Cell (Word q × A)) : ℕ := if x.1 then x.2.1.val else 2^q

def weight (x : Requests q A n) (f : Fin (2^q) → ℕ) :=
  ∑ j, if (x j).1 then f (address (x j).2.1) else 0

def tally (x : Requests q A n) (i : Fin (2^q)) := weight x (fun j => if i = j then 1 else 0)

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem weight_tally (x : Requests q A n) (f : Fin (2^q) → ℕ) :
    weight x f = ∑ i, tally x i * f i := by
  simp only [tally,weight,sum_mul]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j =>
    (if (x j).1 then if i = address (x j).2.1 then 1 else 0 else 0) * f i)]
  refine sum_congr rfl fun j _ => ?_
  cases h : (x j).1 <;> simp [ite_mul]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem tally_sum (x : Requests q A n) : (∑ i, tally x i) = population x := by
  simpa [weight,population] using (weight_tally x (fun _ => 1)).symm

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem code_le (x : Cell (Word q × A)) : code x ≤ 2^q := by
  rw [code]
  split
  · exact (ZMod.val_lt _).le
  · exact le_rfl

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem weight_prefix (x : Requests q A n) {t : ℕ} (ht : t < 2^q) :
    (∑ i, if code (x i) ≤ t then 1 else 0) = weight x (fun i => if i.val ≤ t then 1 else 0) := by
  unfold weight
  apply sum_congr rfl
  intro i _
  cases h : (x i).1 <;> simp [code,address,h,ht.not_ge]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem code_ext {x y : Requests q A n} (hx : Monotone (code ∘ x)) (hy : Monotone (code ∘ y))
    (h : tally x = tally y) : code ∘ x = code ∘ y := by
  refine ordered_ext hx hy (fun i => code_le _) (fun i => code_le _) ?_
  intro t ht
  simp only [Function.comp_apply,weight_prefix _ ht,weight_tally,h]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem tally_perm {x y : Requests q A n} (h : Permutes x y) : tally y = tally x :=
  funext fun i => perm_sum h (fun z => if z.1 then if i = address z.2.1 then 1 else 0 else 0)

omit [Fintype A] [DecidableEq A] in
theorem tally_trim (x : Requests q A n) : tally (trim x) = tally x := by
  funext i
  unfold tally weight
  refine sum_congr rfl fun j _ => ?_
  cases h : (x j).1 <;> simp [trim,keep,h]

end HexagonV2.Lookup
