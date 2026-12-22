import HexagonV2.Marks.Probability
import HexagonV2.Scan.Cost

/-!
# Paying a variable dyadic weight with a prefix of fresh bits

The number of initial ones is the population count of all inclusive
prefix ANDs. A single parallel scan computes these ANDs.
-/

noncomputable section
namespace HexagonV2.Pay
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical
open HexagonV2.Marks HexagonV2.Arithmetic HexagonV2.Scan
open UnitaryQFT.Preprocessing.Wired UnitaryQFT.Preprocessing.Wired.Sampling
open scoped Classical
variable {p g n s k w c a b d r u v m : ℕ} {A B : Type} [Reg A] [Reg B]
  [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


abbrev Fresh (n : ℕ) := Fin n → Bool

def chain (x : Fresh n) (i : Fin n) : Bool := decide (∀ j ≤ i, x j = true)

def first (n b : ℕ) : Fresh n := fun i => decide (i.val < b)

theorem started (x : Fresh n) (i : Fin n) :
    before (fun j => fun b => x j && b) i.val true = true ↔ ∀ j : Fin n, j < i → x j = true := by
  cases n
  · exact Fin.elim0 i
  induction i using Fin.induction with
  | zero => simp [before]
  | succ i ih =>
    rw [Fin.val_succ,before_step _ _ (by omega)]
    change (x i.castSucc && before (fun j => fun b => x j && b) i.castSucc.val true) = true ↔ _
    rw [Bool.and_eq_true,ih]
    have eq : i.succ.val = i.castSucc.val + 1 := rfl
    constructor
    · rintro ⟨h,h'⟩ j hj
      rcases lt_or_eq_of_le (show j ≤ i.castSucc by omega) with hv | rfl
      · exact h' j hv
      · exact h
    · intro h
      exact ⟨h _ (by omega),fun j hj => h j (by omega)⟩

theorem chain_cost : ∃ c : ℕ, ∀ n : ℕ,
    Computes (chain (n:=n)) (c*(n+1)) (c*(Nat.clog 2 n+1)) := by
  obtain ⟨a,ha⟩ := Local.of_fun (fun x : Bool => fun b : Bool => x && b)
  obtain ⟨b,hb⟩ := cost Bool
  obtain ⟨c,hc⟩ := Local.of_fun (fun z : Step Bool × Bool => z.1 true && z.2)
  refine ⟨a+b+c+10,fun n => ?_⟩
  have hh := ((ha.rows (Fin n)).seq (hb n)).fork (Computes.copy (Fresh n))
  have he := hh.seq ((hc.rows (Fin n)).input (split_layout _ _ _).symm)
  apply (he.change ?_).mono
  · simp only [Fresh,width_array,width_bool,Fintype.card_fin]; ring_nf; omega
  · ring_nf; omega
  · intro x
    funext i
    apply Bool.eq_iff_iff.mpr
    change (before (fun j => fun b => x j && b) i.val true && x i) = true ↔ chain x i = true
    rw [Bool.and_eq_true,started,chain,decide_eq_true_eq]
    exact ⟨fun ⟨h,h'⟩ j hj => (lt_or_eq_of_le hj).elim (h j) (fun he => he.symm ▸ h'),
      fun h => ⟨fun j hj => h j hj.le,h i le_rfl⟩⟩


theorem price_first (h : b ≤ n) : price (first n b) = b := by
  rw [price_array]
  have e : (∑ _ : Fin b, (1:ℕ)) = ∑ i : Fin n, price (first n b i) := by
    refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
    · intro i hi
      have hh : ¬ i.val < b := fun he => hi ⟨⟨_,he⟩,rfl⟩
      simp [first,hh]
    · intro i; simp [first]
  rw [← e]; simp

theorem leading (x : Fresh n) (h : b ≤ n) :
    b ≤ price (chain x) ↔ Fits (first n b) (full (Fresh n)) x := by
  have hh : full (Fresh n) = fun _ => true := rfl
  rw [hh,fits_array]
  simp only [first,fits_bool,decide_eq_true_eq]
  constructor
  · intro hb i hi
    by_contra he
    have hu : price (chain x) ≤ price (first n i.val) := by
      rw [price_array,price_array]
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j.val < i.val
      · simp [first,hj,price_bool]; split <;> omega
      · have hv : chain x j = false := by
          simp only [chain,decide_eq_false_iff_not]
          exact fun H => he (H i (by omega))
        simp [hv]
    rw [price_first i.isLt.le] at hu
    omega
  · intro hx
    calc b = price (first n b) := (price_first h).symm
         _ ≤ price (chain x) := by
           rw [price_array,price_array]
           refine sum_le_sum fun i _ => ?_
           by_cases hi : i.val < b
           · have he : chain x i = true := decide_eq_true (fun j hj => hx j (by omega))
             simp [first,hi,he]
           · simp [first,hi]

end HexagonV2.Pay
