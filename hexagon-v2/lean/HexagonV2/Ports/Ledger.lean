import HexagonV2.Ports.Setup
import HexagonV2.Atoms.Budget

/-!
# Counting the labels and their exponents

In a valid placement every factor uses one label. A filler slot
uses an independent comparison and contributes 3p to the exponent.
-/

noncomputable section
namespace HexagonV2.Ports
open LinearQFT LinearQFT.Circuit Finset HexagonV2.Physical HexagonV2.Atoms
open HexagonV2.Factorial HexagonV2.Expansion
open UnitaryQFT.Preprocessing.Wired
open scoped Classical

variable {p q t g m D h u v w n H k a b c s : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

open HexagonV2.Transport HexagonV2.Marks
variable {x J d : Counts m p} {addr : Labels m n p}

open UnitaryQFT
variable {r e B : ℕ}


def regular (q t g D : ℕ) (z : Records n H p) : Prop :=
  ∀ i j, proper q t g D (fields z i j)

def weight (q : ℕ) (z : Records n H p) : ℕ :=
  ∑ i, ∑ j, if (fields z i j).1.1 then exponent q (z.2 i j) else 0

def due (q : ℕ) (z : Records n H p) : ℕ :=
  ∑ i, ∑ j, amount q (fields z i j)

def labels (z : Records n H p) : Sheet n H (Label p) :=
  fun i j => chargeMask (fields z i j)

def occupancy (z : Records n H p) : ℕ :=
  ∑ i, ∑ j, (fields z i j).1.1.toNat

def layout (x J : Counts m p) (addr : Labels m n p) (z : Sheet n H (Label p)) :
    Records n H p := (describe x J addr,z)

variable (z : Sheet n H (Label p))

theorem occupied (C : Coverage H x addr) (J : Counts m p) :
    occupancy (layout x J addr z) = Multiplicity.degree x := by
  simp only [occupancy,fields,layout,is_used]
  exact num_used C

theorem filled (F : Coverage H J addr) (x : Counts m p) :
    (∑ i, ∑ j, (fields (layout x J addr z) i j).1.2.toNat) = Multiplicity.degree J := by
  rw [← num_used F]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← is_used J x]
  cases e : addr i <;> simp only [fields,layout,useAt,filler,primary,position,describe,e]

theorem due_eq (F : Coverage H J addr) (x : Counts m p) :
    due q (layout x J addr z) = weight q (layout x J addr z) + 3*p*Multiplicity.degree J := by
  rw [← filled z F x]
  unfold due weight
  simp only [amount,sum_add_distrib,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases (fields (layout x J addr z) i j).1.2 <;> simp


theorem width_label (p : ℕ) : width (Label p) = 4*p+7 := by
  simp only [Label,Item,width_prod,width_bool,width_word]
  omega

theorem label_price (z : Records n H p) :
    price (labels z) = width (Label p) * occupancy z := by
  simp only [labels,chargeMask,price_array,price_pin,occupancy,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  cases (fields z i j).1.1 <;> simp

theorem weight_lower {z : Records n H p} (hqt : t+128*p ≤ q) (hz : regular q t g D z) :
    100*p*occupancy z ≤ weight q z := by
  simp only [weight,occupancy,mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  cases he : (fields z i j).1.1 with
  | false => simp
  | true =>
    have hh := Atoms.cost_lower hqt (hz i j he)
    simp only [Bool.toNat_true,mul_one,if_true,exponent]
    exact hh.trans (Nat.le_add_right _ _)

end HexagonV2.Ports
