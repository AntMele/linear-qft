import HexagonV2.Lookup.Network
import HexagonV2.Marks.Cylinder

/-!
# Tables with blank rows

A table omits the payload of each inactive row. We use zero as its
canonical representative and count only the active rows.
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

def flags (x : Table A n) : Fin n → Bool := fun i => (x i).1

def population (x : Table A n) : ℕ := ∑ i, if (x i).1 then 1 else 0

def busy (x : Table A n) : Bool := !decide (flags x = zeros (Fin n → Bool))

def Canonical (x : Table A n) : Prop := ∀ i, (x i).1 = false → (x i).2 = zeros A

def trim (x : Table A n) : Table A n := fun i => ((x i).1,keep (x i))

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_eq (x : Table A n) : population x = price (flags x) := by
  simp [population,flags]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem busy_eq (x : Table A n) : busy x = true ↔ ∃ i, (x i).1 = true := by
  rw [busy,Bool.not_eq_true',decide_eq_false_iff_not]
  simp [funext_iff,flags,zeros_array]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_pos (x : Table A n) : 0 < population x ↔ busy x = true := by
  rw [busy_eq]
  simp [population,← Nat.ne_zero_iff_zero_lt]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_perm {x y : Table A n} (h : Permutes x y) :
    population y = population x := by
  obtain ⟨e,he⟩ := h
  exact Fintype.sum_equiv e _ _ fun i => by rw [he]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem busy_perm {x y : Table A n} (h : Permutes x y) :
    busy y = busy x := by
  apply Bool.eq_iff_iff.mpr
  rw [← population_pos,← population_pos,population_perm h]

omit [Fintype A] [DecidableEq A] in
theorem Canonical.perm {x y : Table A n} (hx : Canonical x) (h : Permutes x y) :
    Canonical y := by
  obtain ⟨e,he⟩ := h
  intro i
  rw [he]
  exact hx _

omit [Fintype A] [DecidableEq A] in
theorem trim_canonical (x : Table A n) : Canonical (trim x) := by
  intro i h
  change (x i).1 = false at h
  simp [trim,keep,h]

omit [Fintype A] [DecidableEq A] in
theorem trim_fixed (x : Table A n) (h : Canonical x) : trim x = x := by
  funext i
  cases hi : (x i).1
  · exact Prod.ext rfl (by simp only [trim,keep,hi,h i hi,Bool.false_eq_true,if_false])
  · exact Prod.ext rfl (by simp only [trim,keep,hi,if_true])

omit [Fintype A] [DecidableEq A] in
@[simp] theorem population_trim (x : Table A n) : population (trim x) = population x := rfl

omit [Fintype A] [DecidableEq A] in
@[simp] theorem busy_trim (x : Table A n) : busy (trim x) = busy x := rfl

omit [Fintype A] [DecidableEq A] in
theorem Same.trimmed {x y : Table A n} (h : Same x y) : Same (trim x) (trim y) := h

theorem trim_cost (hc : Mux c) (A : Type) [Reg A] [Fintype A] [DecidableEq A] (n : ℕ) :
    Computes (trim (A:=A) (n:=n)) (n*((c+30)*(width A+1)))
      ((c+30)*(Nat.clog 2 (width A)+1)) := by
  have hs := ((Pick.fst Bool A).compute.fork (keep_cost hc A)).rows (Fin n)
  apply hs.mono
  · rw [Fintype.card_fin,width_bool]
    exact Nat.mul_le_mul_left n (by ring_nf; omega)
  · ring_nf; omega

theorem busy_cost (ht : Tester c) (A : Type) [Reg A] [Fintype A] [DecidableEq A] (n : ℕ) :
    Computes (busy (A:=A) (n:=n)) ((c+30)*(n+1)) ((c+30)*(Nat.clog 2 n+1)) := by
  have hs := ((Pick.fst Bool A).compute.rows (Fin n)).seq (marked_cost ht (Fin n → Bool))
  exact hs.mono (by simp only [width_array,Fintype.card_fin,width_bool,mul_one]; ring_nf; omega)
    (by simp only [width_array,Fintype.card_fin,width_bool,mul_one]; ring_nf; omega)

theorem pin_cost (A : Type) [Reg A] [Fintype A] [DecidableEq A] :
    Computes (fun b => pin b A) (46*(width A+1)) (27*(Nat.clog 2 (width A)+1)) := by
  apply (fill_cost A).change
  intro b
  cases b <;> rfl

end HexagonV2.Lookup
