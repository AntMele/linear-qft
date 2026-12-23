import HexagonV2.WordSeeds.Candidates

/-!
# Counting the low-precision reader trials

The reader is generated from a second search on a word of at most
400 ⌈log₂(2s)⌉ bits. The charge includes one scan to find the working
width and another to recover the chosen list.
-/

namespace HexagonV2.WordSeeds
open LinearQFT LinearQFT.Circuit Matrix Finset UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Twirl
open Bootstrap Calibration
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {w a b c C D F g i j k l m n p q r s t u : ℕ}

set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 480000
set_option maxHeartbeats 1000000

def lowSide (s : ℕ) := 2*Listing.width 4 s 4

def readerPool (C u : ℕ) : List (Listing.Source u) :=
  (List.range (C*u+1)).flatMap fun w =>
    (Search.enumerate (u+w) (C*u)).map fun gs => ⟨w,gs⟩

theorem mem_readerPool (v : Listing.Source u) :
    v ∈ readerPool C u ↔ Bounded v (C*u) := by
  obtain ⟨a,gs⟩ := v
  rw [readerPool,List.mem_flatMap]
  constructor
  · rintro ⟨w,hw,hg⟩
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hg
    cases he
    exact ⟨Nat.le_of_lt_succ (List.mem_range.mp hw),(Search.mem_enumerate _).mp hy⟩
  · rintro ⟨hw,hg⟩
    exact ⟨a,List.mem_range.mpr (Nat.lt_succ_of_le hw),
      List.mem_map.mpr ⟨gs,(Search.mem_enumerate gs).mpr hg,rfl⟩⟩

private theorem length_le {A : Type} (xs : List A) (f : A → ℕ) (h : ∀ x, 1 ≤ f x) :
    xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons,List.map_cons,List.sum_cons,add_comm]
    exact Nat.add_le_add (h x) ih

theorem readerPool_count (C : ℕ) (hu : 1 ≤ u) :
    2*(readerPool C u).length ≤ Bootstrap.searchCost C u := by
  rw [readerPool,List.length_flatMap,searchCost]
  apply Nat.mul_le_mul_left
  apply List.sum_le_sum
  intro w _
  rw [List.length_map]
  apply length_le
  intro gs
  have hb : 0 < widthBound C u := Nat.mul_pos (by omega) hu
  exact (show 0 < 65536*(widthBound C u)^6 by positivity).trans_le (Nat.le_add_left _ _)

namespace Settings

variable (R : Settings)

def readerTrials (s : ℕ) := readerPool R.reader (lowSide s)

theorem reader_selected (hs : 0 < s) :
    Bootstrap.small R.reader (lowSide s) ∈ R.readerTrials s := by
  obtain ⟨hp,hu,_,_⟩ := Listing.scale (by decide : 0 < 4) hs 4
  have hh := R.ok _ 0 hp (by omega)
  exact (mem_readerPool _).mpr ⟨hh.1,hh.2.1⟩

theorem reader_bounds (hs : 0 < s) {v : Listing.Source (lowSide s)}
    (h : v ∈ R.readerTrials s) :
    lowSide s + v.workBits ≤ ((1+R.reader)*400)*digits s ∧
    v.gates.length ≤ (R.reader*400)*digits s := by
  have hv := (mem_readerPool v).mp h
  have h₀ : lowSide s ≤ 400*digits s := (Bootstrap.short_width hs).2
  rw [mul_assoc,mul_assoc R.reader]
  have hw : lowSide s + v.workBits ≤ (1+R.reader)*lowSide s := by
    rw [add_mul,one_mul]; exact Nat.add_le_add_left hv.1 _
  exact ⟨hw.trans (Nat.mul_le_mul_left _ h₀),hv.2.trans (Nat.mul_le_mul_left _ h₀)⟩

theorem reader_visits (hs : 0 < s) :
    2*(R.readerTrials s).length ≤ (Bootstrap.make R.reader s).cost := by
  rw [Bootstrap.make,dif_pos hs]
  exact (readerPool_count R.reader (Bootstrap.short_width hs).1).trans (Nat.le_add_right _ _)

theorem reader_charge :
    ∃ L : ℕ, ∀ s ≥ 1, (Bootstrap.make R.reader s).cost ≤ 2^(L*s) :=
  Bootstrap.make_cost R.ok

theorem reader_count :
    ∃ L : ℕ, ∀ s ≥ 1, 2*(R.readerTrials s).length ≤ 2^(L*s) := by
  obtain ⟨L,hL⟩ := R.reader_charge
  exact ⟨L,fun s hs => (R.reader_visits hs).trans (hL s hs)⟩

end Settings

end HexagonV2.WordSeeds
