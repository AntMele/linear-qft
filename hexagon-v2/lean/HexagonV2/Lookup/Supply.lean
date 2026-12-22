import HexagonV2.Lookup.Ledger

/-!
# Supplying a variable number of block copies

The count description and the rank router have separate masks.
Accepted counts specify the nonempty set through their nonzero
words. Once the multiplicities are identified, both masks depend
only on the request list.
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

structure Supply (q n a b : ℕ) where
  guess : Guess (Word (q+1)) (2^q) (q+1) a
  driver : Transport.Replicator (2^q) n (q+1) q b

namespace Supply

variable (S : Supply q n a b)

abbrev Coins (S : Supply q n a b) := S.guess.Coins × S.driver.Coins
abbrev Input (S : Supply q n a b) (d : ℕ) := (Bool × Segments q d) × S.Coins

def mask (v : Sizes q) : S.Coins := (S.guess.mask (identify v),S.driver.mask v)

def expected (v : Sizes q) : S.Coins := (S.guess.expected (identify v),S.driver.expected v)

def run (z : S.Input d) : Copies q d n × Bool × S.Coins :=
  let g := S.guess.run (z.1.1,z.2.1)
  let t := S.driver.run (Headers q d) ((amounts g.1,indexBlocks z.1.2),z.2.2)
  (t.1,(g.2.1 && countOK g.1) && t.2.1,g.2.2,t.2.2)

theorem correct (v : Sizes q) (y : Segments q d) (r : S.Coins)
    (hv : Transport.total v ≤ 2^q) (h : Fits (S.mask v) (S.expected v) r) :
    S.run ((busy (identify v),y),r) = (Make (S.driver.labels v) y,true,S.mask v) := by
  obtain ⟨hg,hd⟩ := fits_prod.mp h
  have he := S.guess.correct _ _ (identify_clean v) hg
  have hr := S.driver.correct (Headers q d) v (indexBlocks y) r.2 hv hd
  simp only [run,he,hr,countOK,amounts_identify,hv,decide_true,Bool.and_true,mask,Make]

theorem sound (l : Bool) (y : Segments q d) (r : S.Coins)
    (h : (S.run ((l,y),r)).2.1 = true) :
    ∃ v : Sizes q, Transport.total v ≤ 2^q ∧
      (S.run ((l,y),r)).1 = Make (S.driver.labels v) y ∧
      (busy (identify v) = l → Fits (S.mask v) (S.expected v) r) := by
  let g := S.guess.run (l,r.1)
  let v := amounts g.1
  let h0 := indexBlocks y
  have hh : ((g.2.1 && countOK g.1) && (S.driver.run (Headers q d) ((v,h0),r.2)).2.1) = true := h
  simp only [Bool.and_eq_true] at hh
  have hu : Transport.total v ≤ 2^q := sizes_small hh.1.2
  have hd := (S.driver.valid (Headers q d) v h0 r.2 hu).mp hh.2
  have he := S.driver.correct (Headers q d) v h0 r.2 hu hd
  refine ⟨v,hu,congrArg Prod.fst he,fun hl => fits_prod.mpr ⟨?_,hd⟩⟩
  have hx : identify v = g.1 := by
    have := hh.1.2
    simp only [countOK,Bool.and_eq_true,decide_eq_true_eq] at this
    exact this.1
  apply S.guess.valid _ _ (identify_clean v)
  · rw [hl]; exact hx.symm
  · rw [hl]; exact hh.1.1

theorem price_bound (v : Sizes q) (hv : Transport.total v ≤ 2^q) :
    price (S.mask v) ≤ (a+b)*Transport.total v*(q+2) := by
  rw [mask,price_prod]
  apply (Nat.add_le_add (S.guess.price_le _) (S.driver.price_le _ hv)).trans
  apply (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (identify_count v))) _).trans
  ring_nf
  omega

end Supply

end HexagonV2.Lookup
