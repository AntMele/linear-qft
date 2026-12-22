import HexagonV2.Lookup.Blocks

/-!
# Cross-checking the two sorted lists

Agreement determines the multiplicity of each block and all choices
on active copies. On passing the comparison, the tests on individual
copies are equivalent to the original queries.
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

structure Ledger (q d n u c : ℕ) where
  requests : SimpleSort (Probe d) q n u c
  copies : RankSort (Probe d) q (q+1) n u c

namespace Ledger

variable (L : Ledger q d n u c)

abbrev Coins (L : Ledger q d n u c) :=
  L.requests.Coins × Choices n d × L.copies.Coins

def plan (x : Jobs q d n) (z : Tags q (q+1) n) :=
  assign L.copies (L.requests.sorted x) z

def mask (x : Jobs q d n) (z : Tags q (q+1) n) : L.Coins :=
  (L.requests.mask x,coinsFor z (Probe d),L.copies.mask (assigned z (L.plan x z)))

def expected (x : Jobs q d n) (z : Tags q (q+1) n) : L.Coins :=
  (L.requests.expected x,L.plan x z,L.copies.expected (assigned z (L.plan x z)))

def agree (x : Jobs q d n) (z : Tags q (q+1) n) (a : Choices n d) :=
  strip ∘ L.copies.sorted (assigned z a) = L.requests.sorted x

abbrev Input (L : Ledger q d n u c) := (Jobs q d n × Copies q d n) × L.Coins

def run (v : L.Input) : (Bool × Bool) × L.Coins :=
  let x := L.requests.run (v.1.1,v.2.1)
  let r := L.copies.run (fillRows (v.1.2,v.2.2.1),v.2.2.2)
  let ok := (x.2.1 && r.2.1) && decide (strip ∘ r.1 = x.1)
  ((ok,testRows (v.1.2,v.2.2.1)),x.2.2,choicePins v.1.2,r.2.2)

variable {v : Sizes q} {z : Tags q (q+1) n} {x : Jobs q d n}

theorem agreement (hx : population x ≤ 2^q) (hz : Transport.Requested v z)
    (a : Choices n d) :
    L.agree x z a ↔ v = sizes x ∧ Fits (coinsFor z (Probe d)) (L.plan x z) a := by
  have hc := (trim_canonical x).perm (L.requests.perm x)
  rw [agree,match_rows L.copies hz _ hc (simple_order L.requests x) a,
    simple_tally]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h
    exact funext fun i => (ZMod.val_injective _) ((congrFun h i).trans (sizes_val hx i).symm)
  · rintro rfl
    exact funext (sizes_val hx)

theorem agree_test {a : Choices n d} (h : L.agree x z a) (y : Segments q d) :
    testRows (Make z y,a) = true ↔ QueriesOK x y := by
  rw [testRows_make,← ok_rank L.copies,h,ok_simple]

theorem same_choices {a b : Choices n d} (h : Fits (coinsFor z (Probe d)) a b) :
    assigned z b = assigned z a := by
  funext i
  have hi := fits_pin.mp (fits_array.mp h i)
  cases hz : z i
  · simp [assigned,ticket,hz]
  · have hh := hi (by simp [hz])
    simp [assigned,hh]

theorem passing (x : Jobs q d n) (z : Tags q (q+1) n) (y : Segments q d) (r : L.Coins) :
    (L.run ((x,Make z y),r)).1.1 = true ↔
      Fits (L.requests.mask x) (L.requests.expected x) r.1 ∧
      Fits (L.copies.mask (assigned z r.2.1)) (L.copies.expected (assigned z r.2.1)) r.2.2 ∧
      L.agree x z r.2.1 := by
  simp only [run,fillRows_make,Bool.and_eq_true,decide_eq_true_eq,L.requests.valid,
    L.copies.valid,and_assoc]
  refine and_congr_right fun h => and_congr_right fun k => ?_
  rw [L.requests.correct x _ h,L.copies.correct _ _ k]
  rfl

theorem valid (hx : population x ≤ 2^q) (hz : Transport.Requested v z)
    (y : Segments q d) (r : L.Coins) :
    (L.run ((x,Make z y),r)).1.1 = true ↔
      v = sizes x ∧ Fits (L.mask x z) (L.expected x z) r := by
  rw [passing,L.agreement hx hz]
  simp only [mask,expected,fits_prod]
  constructor
  · rintro ⟨hb,hr,hv,ha⟩
    rw [same_choices ha] at hr
    exact ⟨hv,hb,ha,hr⟩
  · rintro ⟨hv,hb,ha,hr⟩
    exact ⟨hb,by rwa [same_choices ha],hv,ha⟩

theorem charged (x : Jobs q d n) (z : Tags q (q+1) n) (y : Segments q d)
    (r : L.Coins) (h : Fits (L.mask x z) (L.expected x z) r) :
    (L.run ((x,Make z y),r)).2 = L.mask x z := by
  simp only [mask,expected,fits_prod] at h
  simp only [run,fillRows_make,choicePins_make,same_choices h.2.1,L.requests.correct x _ h.1,
    L.copies.correct _ _ h.2.2,mask]

theorem tested (x : Jobs q d n) (z : Tags q (q+1) n) (y : Segments q d) (r : L.Coins)
    (h : (L.run ((x,Make z y),r)).1.1 = true) :
    (L.run ((x,Make z y),r)).1.2 = true ↔ QueriesOK x y :=
  L.agree_test ((L.passing x z y r).mp h).2.2 y

end Ledger

end HexagonV2.Lookup
