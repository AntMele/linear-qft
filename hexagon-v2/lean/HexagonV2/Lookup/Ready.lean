import HexagonV2.Lookup.Wired

/-!
# Choosing the block length

The least power of two at least the cube of one plus the address
width suffices for the sorts. Rounding still permits as many slots
as the fourth-power bound requires.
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

/-- Round the block length up to a power of two. -/
theorem split_length (hn : 0 < n) (h : n*(u+1)^4 ≤ 2^u) :
    ∃ q d : ℕ, u = q+d ∧ n ≤ 2^q ∧ (q+d+1)^3 ≤ 2^d := by
  by_cases hu : u = 0
  · subst u
    exact ⟨0,0,rfl,by simpa using h,by decide⟩
  let d := Nat.clog 2 ((u+1)^3)
  have he : 1 < (u+1)^3 := lt_of_lt_of_le (by omega : 1 < u+1)
    (Nat.le_self_pow (by decide) _)
  have hd : 0 < d := Nat.clog_pos (by decide) he
  have hr : 2^d ≤ (u+1)^4 := by
    have hc : 2^d.pred < (u+1)^3 := Nat.pow_pred_clog_lt_self (by decide) he
    calc
      _ = 2^d.pred*2 := by rw [← pow_succ,show d.pred+1=d from Nat.succ_pred_eq_of_pos hd]
      _ ≤ (u+1)^3 * (u+1) := Nat.mul_le_mul hc.le (by omega)
      _ = _ := (pow_succ _ 3).symm
  have hw := (Nat.mul_le_mul_left n hr).trans h
  have hk : d ≤ u := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_left _ hn).trans hw)
  have hq : u-d+d = u := Nat.sub_add_cancel hk
  refine ⟨u-d,d,hq.symm,?_,by rw [hq]; exact Nat.le_pow_clog (by decide) _⟩
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^d)
  rw [← pow_add,hq]
  exact hw

def factor (s : ℕ) := 2^s*(1+(s+3)^3)+(s+3)+(s+3)^3

theorem volume_bound (s : ℕ) (h : (q+d+1)^3 ≤ 2^d) :
    volume (2^s*2^q) d (span s q d) ≤ factor s * 2^(q+d) := by
  have hs := Nat.pow_le_pow_left (span_bound s q d) 3
  rw [mul_pow] at hs
  have hb := hs.trans (Nat.mul_le_mul_left _ h)
  rw [volume,pow_add]
  apply (Nat.mul_le_mul_left _ (Nat.add_le_add_left hb (2^d))).trans
  apply le_trans _ (Nat.mul_le_mul_right (2^q*2^d)
    (show 2^s*(1+(s+3)^3) ≤ factor s by unfold factor; omega))
  exact le_of_eq (by ring)

def constant (s r a b c : ℕ) := (r+(a+b+2*c+1))*factor s + 9

theorem ready (P : Setup q d (2^s*2^q) (span s q d) a b c)
    (hk : k ≤ 2^q) (h : (q+d+1)^3 ≤ 2^d)
    (hv : Cost (volume (2^s*2^q) d (span s q d)) (span s q d+1) r (P.verify (k:=k)))
    (hc : Cost (volume (2^s*2^q) d (span s q d)) (span s q d+1) r (P.charge (k:=k))) :
    Nonempty (Reader k (q+d) (constant s r a b c)) := by
  let g := readdress (n:=k) q d (2^s*2^q)
  have hl := shape_span s q d
  have hn := hl.lower
  have hw := volume_bound s h
  have ht := (span_bound s q d).trans (Nat.mul_le_mul_right _
    (show s+3 ≤ factor s by unfold factor; omega))
  have hr : r*factor s ≤ constant s r a b c := by unfold constant; rw [add_mul r]; omega
  have hm := ((hc.factor hw ht).mono hr)
  refine ⟨⟨P.Coins,fun x => P.mask (g x),fun x => P.expected (g x),P.charge,P.verify,
    hm.width_le,?_,((hv.factor hw ht).mono hr).comp,hm.comp,P.verify_spec hk hn,
    P.charge_spec hk hn⟩⟩
  intro x
  have hp : population (g x) = population x := readdress_population _ (hk.trans hn)
  have hx := hp.trans_le ((population_le x).trans hk)
  apply (P.price_le hl hx).trans
  rw [hp]
  have hh := Nat.pow_le_pow_left (span_bound s q d) 3
  rw [mul_pow] at hh
  apply (Nat.mul_le_mul_left _ hh).trans
  have hf : (a+b+2*c+1)*(s+3)^3 ≤ constant s r a b c :=
    (Nat.mul_le_mul (Nat.le_add_left _ r) (by unfold factor; omega : (s+3)^3 ≤ factor s)).trans
      (Nat.le_add_right _ _)
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf))
  exact le_of_eq (by ring)


theorem empty_reader (u : ℕ) (hc : 9 ≤ c) : Nonempty (Reader 0 u c) := by
  refine ⟨⟨Unit,fun _ => (),fun _ => (),fun _ => (),fun _ => true,by simp,
    fun _ => by simp,?_,?_,?_,fun _ _ _ => rfl⟩⟩
  · have hh := Nat.le_mul_of_pos_right c (by positivity : 0 < 2^u)
    exact (Computes.const _ true).mono (by rw [width_bool]; omega) (by ring_nf; omega)
  · exact (Computes.const _ ()).mono (by simp) (by ring_nf; omega)
  · intro x z y
    simp [Answers]

/-- Every active query fixes only cubically many address-width bits.
The verification and the computation of the mask both have linear
gate count and logarithmic depth. -/
theorem reading (F : Transport.Family s b) : ∃ c : ℕ, Reading c := by
  obtain ⟨a,c,h⟩ := setups F
  obtain ⟨r,hr⟩ := Setup.finished_cost a b c
  refine ⟨constant s r a b c,fun n u hn => ?_⟩
  by_cases he : n = 0
  · subst n
    exact empty_reader u (Nat.le_add_left _ _)
  obtain ⟨q,d,rfl,hk,hw⟩ := split_length (by omega : 0 < n) hn
  obtain ⟨P⟩ := h q d
  obtain ⟨hv,hc⟩ := hr P n (shape_span s q d)
  exact ready P hk hw hv hc

end HexagonV2.Lookup
