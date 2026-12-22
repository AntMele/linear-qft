import HexagonV2.Lookup.LedgerCost

/-!
# Cost of the ranked copies

The count checks and the driver run at the common gate and depth
scales of the blocked table. Their masks fit on the same scale.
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

namespace Supply

variable (S : Supply q n a b)

theorem width_le (h : Shape q d n u) : width S.Coins ≤ (a+b)*volume n d u := by
  rw [width_prod,add_mul]
  have hw := S.guess.width_le
  rw [mul_assoc] at hw
  exact Nat.add_le_add (hw.trans (Nat.mul_le_mul_left _ h.counts))
    (S.driver.width_le.trans (Nat.mul_le_mul_left _ (h.lower.trans (Shape.slots _ _ _))))

theorem guess_cost (h : Shape q d n u) :
    Cost (volume n d u) (u+1) a S.guess.run := by
  have he := S.guess.computes
  rw [mul_assoc] at he
  exact (Cost.as_cost he).rebase h.counts (Nat.add_le_add_right h.q_le 1)

theorem driver_cost (h : Shape q d n u) :
    Cost (volume n d u) (u+1) (b*10) (S.driver.run (Headers q d)) := by
  have hu := h.q_le
  have hs := h.counts
  have ht := h.table
  have hw : 2^q*(q+1+width (Headers q d)+q+1) ≤ 4*volume n d u := by
    rw [width_prod,width_word,width_word]
    ring_nf at hs ht ⊢
    omega
  have hh : q+1 + width (Headers q d) ≤ 4*volume n d u :=
    (Nat.le_add_right _ (q+1)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^q)).trans (by rwa [← add_assoc]))
  have hl := h.scale.clog hh
  apply Cost.of_comp (S.driver.computes (Headers q d))
  · rw [mul_assoc b,mul_assoc b]
    exact Nat.mul_le_mul_left b (hw.trans (Nat.mul_le_mul_right _ (by decide)))
  · rw [Transport.time,mul_assoc b]
    exact Nat.mul_le_mul_left b (by omega)

theorem cost (a b : ℕ) :
    ∃ r : ℕ, ∀ {q d n u : ℕ} (S : Supply q n a b), Shape q d n u →
      Cost (volume n d u) (u+1) r (S.run (d:=d)) := by
  obtain ⟨t,ht⟩ := countOK_cost
  obtain ⟨m,hm⟩ := Local.combine
  refine ⟨?r,fun {q d n u} S h => ?_⟩
  swap
  have s := h.scale
  have hw : width Bool ≤ 1*volume n d u := by rw [width_bool,one_mul]; exact s.gates
  have hx := ((Cost.copy s hw).onFirst (Segments q d)).onFirst S.Coins
  have hy := ((indexBlocks_cost h).onSecond Bool).onFirst S.Coins
  have hc := (Cost.copy s (S.width_le h)).onSecond (Bool × Segments q d)
  have hg := (hx.fork (hc.fst s)).seq (S.guess_cost h)
  have hp := hg.fst s
  have hu : 2^q*(q+1) ≤ volume n d u :=
    (Nat.mul_le_mul_left _ (by omega : q+1 ≤ q+2)).trans h.counts
  have hd := Nat.le_trans h.q_le (Nat.le_succ u)
  have hv := hp.seq ((amounts_cost q).rebase hu hd)
  have hs := ((hv.fork hy).fork (hc.snd s)).seq (S.driver_cost h)
  have hm' := hp.seq ((ht q).rebase hu hd)
  have hok := (((hg.snd s).fst s).both hm' s hm).both ((hs.snd s).fst s) s hm
  exact (hs.fst s).fork (hok.fork (((hg.snd s).snd s).fork ((hs.snd s).snd s)))

end Supply

end HexagonV2.Lookup
