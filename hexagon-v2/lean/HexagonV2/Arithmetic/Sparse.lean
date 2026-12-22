import HexagonV2.Arithmetic.Pair
import HexagonV2.Arithmetic.Matching

/-!
# A linear-size, constant-depth circuit for one sparse layer

The constants depend on the degree bound. All words in one matching
are read in parallel, and each row accumulates its sum in two words.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

open HexagonV2.Checks HexagonV2.Network
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {E : Matrix J I ℤ} {B C : ℕ}

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

abbrev Rows (I : Type) (s : ℕ) := I → Saved s

def readRows (x : Rows I s) := fun i => value (x i)

def stored (E : Matrix J I ℤ) (s g d : ℕ) : Prop :=
  ∃ f : Rows I s → Rows J s, Computes f g d ∧
    ∀ x, readRows (f x) = encode E (readRows x)

theorem stored.mono (h : stored E s g d) (hg : g ≤ a) (hd : d ≤ b) :
    stored E s a b := by
  obtain ⟨f,h,e⟩ := h
  exact ⟨_,h.mono hg hd,e⟩

def chooseRow (p : J → Option I) (x : Rows I s) : Rows J s :=
  fun j => ((p j).map x).getD (zeros (Saved s))

theorem choose_cost (p : J → Option I) (hi : ∀ i j k, p i = some k → p j = some k → i = j) :
    Computes (chooseRow (s:=s) p) (Fintype.card J*s*20) 9 := by
  have he : 10*width (Rows J s) = Fintype.card J*s*20 := by
    simp only [Rows,Saved,width_array,width_prod,width_word]
    ring
  rw [← he]
  exact (Pick.cells (Saved s) p hi).compute

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem choose_value (p : J → Option I) (x : Rows I s) (j : J) :
    value (chooseRow p x j) = ((p j).map (readRows x)).getD 0 := by
  cases h : p j <;> simp [chooseRow,h,readRows,value,Saved]

def charge (c k : ℕ) := 2+k*(20+c)

theorem all_colors (hc : ∀ s, Computes (plus (s:=s)) (s*C) C)
    (r : Color B → J → Option I)
    (hr : ∀ t i j k, r t i = some k → r t j = some k → i = j)
    (S : Finset (Color B)) :
    ∃ f : Rows I s → Rows J s, Computes f (Fintype.card J*s*charge C S.card) (charge C S.card) ∧
      ∀ x j, value (f x j) = ∑ t ∈ S, ((r t j).map (readRows x)).getD 0 := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨_,(Computes.zero (Rows I s) (Rows J s)).mono ?_ (Nat.zero_le _),?_⟩
    · simp [Rows,Saved,charge]; nlinarith
    · intro x j
      simp [Rows,Saved,value]
  | @insert t S ht ih =>
    obtain ⟨f,hf,ef⟩ := ih
    have hh := ((choose_cost (s:=s) (r t) (hr t)).fork hf).seq (zip_cost hc)
    refine ⟨_,hh.mono ?_ ?_,?_⟩
    · rw [card_insert_of_notMem ht]
      unfold charge
      exact le_of_eq (by ring)
    · rw [card_insert_of_notMem ht]
      unfold charge
      rw [Nat.add_mul]
      omega
    · intro x j
      exact (zip_value _ _ _).trans (by rw [choose_value,ef,Finset.sum_insert ht])

theorem sparse_cost (hc : ∀ s, Computes (plus (s:=s)) (s*C) C) (h : Sparse E B) :
    stored E s (Fintype.card J*s*charge C ((B+1)^2)) (charge C ((B+1)^2)) := by
  obtain ⟨r,hr,he⟩ := matching h
  obtain ⟨f,hf,ef⟩ := all_colors (s:=s) hc r hr univ
  rw [card_univ,show Fintype.card (Color B) = (B+1)^2 by simp [Color,pow_two]] at hf
  exact ⟨f,hf,fun x => funext (fun j => (ef x j).trans (he (readRows x) j))⟩
end HexagonV2.Arithmetic
