import HexagonV2.Lookup.Padding
import HexagonV2.Lookup.BatchContract

/-!
# Sparse lists of requests

First test the capacity, then compress the live slots. The compressor
preserves the number of incorrect proposed answers, so the bit test
on the compressed list is equivalent to the original one.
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

open UnitaryQFT.Preprocessing.Wired

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_support (x : Table A n) :
    (Compact.support (flags x)).card = population x := by
  simp [Compact.support,population,flags]

omit [Fintype A] [DecidableEq A] [Reg A] in
theorem population_count (x : Table A n) :
    Checks.count (flags x) = population x := population_support x

def errors (y : Word (2^u)) (a : Probe u) : ℕ :=
  if bit y a.1.val = a.2 then 0 else 1

theorem error_free (x : Queries n u) (y : Word (2^u)) :
    Answers x y ↔
      Replicate.weight (flags x,fun i => (x i).2) (errors y) = 0 := by
  rw [Replicate.weight,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp [errors,Answers,flags]

structure PackedReader (n m k u a b : ℕ) where
  level : ℕ
  level_le : level ≤ u
  slots : 2^level*(u+1) ≤ 2*2^u
  driver : Transport.Compressor n m k level a
  reader : Reader m u b

namespace PackedReader

variable (D : PackedReader n m k u a b)

abbrev Coins (D : PackedReader n m k u a b) := D.driver.Coins × D.reader.Coins
abbrev Input (D : PackedReader n m k u a b) := Queries n u × D.Coins

def short (x : Queries n u) : Queries m u :=
  (splitRows _ _ _).symm (Transport.rows (D.driver.labels (flags x)) (fun i => (x i).2))

def mask (x : Queries n u) : D.Coins :=
  (D.driver.mask (flags x),D.reader.mask (D.short x))

def expected (x : Queries n u) : D.Coins :=
  (D.driver.expected (flags x),D.reader.expected (D.short x))

def packing (z : Queries n u × D.driver.Coins) : Queries m u × Bool × D.driver.Coins :=
  let v := D.driver.run (Probe u) (splitRows _ _ _ z.1,z.2)
  ((splitRows _ _ _).symm v.1,v.2)

def verify (z : D.Input × Word (2^u)) : Bool :=
  let x := z.1.1
  let r := z.1.2
  let v := D.packing (x,r.1)
  (decide (population x ≤ 2^k) && v.2.1) && D.reader.verify ((v.1,r.2),z.2)

def charge (z : D.Input) : D.Coins :=
  let v := D.packing (z.1,z.2.1)
  (v.2.2,D.reader.charge (v.1,z.2.2))

variable {x : Queries n u}

theorem packed (hx : population x ≤ 2^k) :
    Transport.Packed (flags x) (D.driver.labels (flags x)) :=
  D.driver.packed _ (by rwa [population_support])

theorem short_count (hx : population x ≤ 2^k) : population (D.short x) = population x := by
  rw [← population_support,← population_support]
  exact Transport.Packed.card (D.packed hx)

theorem short_ok (hx : population x ≤ 2^k) (y : Word (2^u)) :
    Answers (D.short x) y ↔ Answers x y := by
  rw [error_free,error_free]
  exact iff_of_eq (congrArg (fun w : ℕ => w=0)
    (Transport.Packed.weight (D.packed hx) (fun i => (x i).2) (errors y)))

theorem packing_valid (hx : population x ≤ 2^k) (r : D.driver.Coins) :
    (D.packing (x,r)).2.1 = true ↔
      Fits (D.driver.mask (flags x)) (D.driver.expected (flags x)) r :=
  D.driver.valid (Probe u) (flags x) (fun i => (x i).2) r (by rwa [population_support])

theorem packing_correct (hx : population x ≤ 2^k) (r : D.driver.Coins)
    (h : Fits (D.driver.mask (flags x)) (D.driver.expected (flags x)) r) :
    D.packing (x,r) = (D.short x,true,D.driver.mask (flags x)) := by
  have he := D.driver.correct (Probe u) (flags x) (fun i => (x i).2) r
    (by rwa [population_support]) h
  exact congrArg (fun z => ((splitRows _ _ _).symm z.1,z.2)) he

theorem correct (x : Queries n u) (r : D.Coins) (hx : population x ≤ 2^k)
    (h : Fits (D.mask x) (D.expected x) r) : D.charge (x,r) = D.mask x := by
  obtain ⟨hb,hr⟩ := fits_prod.mp h
  simp only [charge,D.packing_correct hx r.1 hb,D.reader.correct _ _ hr,mask]

theorem valid (x : Queries n u) (r : D.Coins) (y : Word (2^u)) :
    D.verify ((x,r),y) = true ↔
      population x ≤ 2^k ∧ Fits (D.mask x) (D.expected x) r ∧ Answers x y := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,and_assoc,mask,expected,fits_prod]
  refine and_congr_right fun hx => ?_
  rw [D.packing_valid hx]
  exact and_congr_right fun hb => by
    rw [D.packing_correct hx _ hb]
    exact (D.reader.valid _ _ _).trans (and_congr_right fun _ => D.short_ok hx y)

theorem price_bound (hx : population x ≤ 2^k) :
    price (D.mask x) ≤ (a+b)*population x*(u+1)^3 := by
  have hc := D.driver.price_le (flags x) (by rwa [population_support])
  have hr := D.reader.price_le (D.short x)
  rw [population_support] at hc
  rw [D.short_count hx] at hr
  rw [mask,price_prod,add_mul,add_mul]
  exact Nat.add_le_add (hc.trans (Nat.mul_le_mul_left _
    ((Nat.add_le_add_right D.level_le 1).trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)))) hr

end PackedReader

end HexagonV2.Lookup
