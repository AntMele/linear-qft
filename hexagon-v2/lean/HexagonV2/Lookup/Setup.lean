import HexagonV2.Lookup.Supply

/-!
# Verified multiselection on a blocked table

The verifier has two independent descriptions, one for producing
ranked copies and one for matching them to requests. The accepting
description is independent of every table bit. We may therefore
compute its mask with any table, including an all-zero table.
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

structure Setup (q d n u a b c : ℕ) where
  supply : Supply q n a b
  ledger : Ledger q d n u c

namespace Setup

variable (P : Setup q d n u a b c)

abbrev Coins (P : Setup q d n u a b c) := P.supply.Coins × P.ledger.Coins
abbrev Input (P : Setup q d n u a b c) := (Jobs q d n × P.Coins) × Segments q d

def labels (x : Jobs q d n) := P.supply.driver.labels (sizes x)

def mask (x : Jobs q d n) : P.Coins :=
  (P.supply.mask (sizes x),P.ledger.mask x (P.labels x))

def expected (x : Jobs q d n) : P.Coins :=
  (P.supply.expected (sizes x),P.ledger.expected x (P.labels x))

def run (v : P.Input) : Bool × P.Coins :=
  let x := v.1.1
  let r := v.1.2
  let s := P.supply.run ((busy x,v.2),r.1)
  let t := P.ledger.run ((x,s.1),r.2)
  ((s.2.1 && t.1.1) && t.1.2,s.2.2,t.2)

variable {x : Jobs q d n}

theorem correct (hx : population x ≤ 2^q) (y : Segments q d) (r : P.Coins)
    (h : Fits (P.mask x) (P.expected x) r) :
    (P.run ((x,r),y)).2 = P.mask x ∧
    ((P.run ((x,r),y)).1 = true ↔ QueriesOK x y) := by
  obtain ⟨hg,ht⟩ := fits_prod.mp h
  have hu := (sizes_total hx).trans_le hx
  have he := P.supply.correct _ y _ hu hg
  rw [sizes_busy hx] at he
  have hz : Transport.Requested (sizes x) (P.supply.driver.labels (sizes x)) :=
    P.supply.driver.requested _ hu
  have hp := (P.ledger.valid hx hz y r.2).mpr ⟨rfl,ht⟩
  have hc := P.ledger.charged x (P.labels x) y r.2 ht
  have hv := P.ledger.tested x _ y r.2 hp
  simp only [run,he,mask,labels,hp,Bool.and_true,Bool.true_and]
  exact ⟨Prod.ext rfl hc,hv⟩

theorem valid (hx : population x ≤ 2^q) (y : Segments q d) (r : P.Coins) :
    (P.run ((x,r),y)).1 = true ↔ Fits (P.mask x) (P.expected x) r ∧ QueriesOK x y := by
  constructor
  · intro h
    simp only [run,Bool.and_eq_true] at h
    obtain ⟨v,hv,he,hc⟩ := P.supply.sound (busy x) y r.1 h.1.1
    rw [he] at h
    have hz : Transport.Requested v (P.supply.driver.labels v) := P.supply.driver.requested _ hv
    obtain ⟨rfl,ht⟩ := (P.ledger.valid hx hz y r.2).mp h.1.2
    exact ⟨fits_prod.mpr ⟨hc (sizes_busy hx),ht⟩,(P.ledger.tested _ _ _ _ h.1.2).mp h.2⟩
  · rintro ⟨h,hq⟩
    exact (P.correct hx y r h).2.mpr hq

theorem price_bound (hx : population x ≤ 2^q) :
    price (P.mask x) ≤
      (a+b)*population x*(q+2) + 2*c*population x*(u+1)^3 + population x*(d+1) := by
  let z := P.labels x
  have ht := sizes_total hx
  have hu := ht.trans_le hx
  have hp := P.supply.price_bound _ hu
  have hz : Transport.Requested (sizes x) z := P.supply.driver.requested _ hu
  have hl := P.ledger.requests.price_le x
  have hr := P.ledger.copies.price_le (assigned z (P.ledger.plan x z))
  have he := coins_price hz (Probe d)
  rw [assigned_count hz,ht] at hr
  rw [ht] at hp
  rw [ht,width_prod,width_word,width_bool] at he
  rw [mask,price_prod]
  change price (P.supply.mask (sizes x)) + price (P.ledger.mask x z) ≤ _
  simp only [Ledger.mask,price_prod,he]
  rw [price_prod] at hp
  ring_nf at hp hl hr ⊢
  omega

end Setup

end HexagonV2.Lookup
