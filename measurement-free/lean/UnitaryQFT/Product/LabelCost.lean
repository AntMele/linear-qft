import UnitaryQFT.Product.LabelLayout

/-! The chunk lengths are powers of two. We compute their products
with the indices by wiring alone, then use a constant number of word
additions, subtractions and comparisons to fill the record. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding

variable {s p q : ℕ}

private theorem fa (s : ℕ) : Projection (fun z : Padded s => z.1.1) :=
  Projection.fst.comp Projection.fst
private theorem fb (s : ℕ) : Projection (fun z : Padded s => z.1.2) :=
  Projection.snd.comp Projection.fst
private theorem fl (s : ℕ) : Projection (fun z : Padded s => z.2.1) :=
  Projection.fst.comp Projection.snd
private theorem fi (s : ℕ) : Projection (fun z : Padded s => z.2.2.1) :=
  Projection.fst.comp (Projection.snd.comp Projection.snd)
private theorem fj (s : ℕ) : Projection (fun z : Padded s => z.2.2.2) :=
  Projection.snd.comp (Projection.snd.comp Projection.snd)

theorem live_cost (s p q : ℕ) : Computes (live (s:=s) p q) (2000*(logSize s+1)) := by
  have ha := (ExactWord.field (fa s) le_rfl).below (blocks s q)
  have hb := (ExactWord.field (fb s) le_rfl).below (blocks s q)
  have hl := (ExactWord.field (fl s) le_rfl).below (steps s p+1)
  have hi := (ExactWord.field (fi s) le_rfl).below q
  have hj := (ExactWord.field (fj s) le_rfl).below q
  exact ((((ha.conjunction hb).conjunction hl).conjunction hi).conjunction hj).mono (by omega)

private def wide (s : ℕ) := logSize s + logSize s + 3

private theorem scale_cost {f : Padded s → Word (logSize s)}
    (hf : Projection f) (ht : ∃ k : ℕ, q = 2^k) (hs : q ≤ s) :
    ExactWord (wide s) (fun z => q*(f z).val) 0 := by
  obtain ⟨k,rfl⟩ := ht
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have : k ≤ logSize s := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by omega)
  exact ExactWord.shifted hf (by unfold wide; omega)

private theorem num_bounds (x : Word (logSize s)) (hs : q ≤ s) :
    q*x.val ≤ 2^(logSize s+logSize s) ∧ x.val ≤ 2^(logSize s+logSize s) ∧
      s ≤ 2^(logSize s+logSize s) := by
  have hc : 2*s ≤ 2^logSize s := Nat.le_pow_clog (by decide : 1 < 2) _
  have hx := ZMod.val_lt x
  have := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show logSize s ≤ logSize s+logSize s by omega)
  exact ⟨by rw [pow_add]; exact Nat.mul_le_mul (by omega) hx.le, by omega, by omega⟩

private theorem flags_cost (hs : p ≤ s) (hq : q ≤ s)
    (hd : ExactWord (wide s) (delta (s:=s) q) (addBudget (wide s))) :
    Computes (fun z : Padded s => polarity s p (delta q z) z.2.1.val) (5000*(wide s+1)) := by
  have hroom : 2^wide s = 2^(logSize s+logSize s)*8 := pow_add _ _ _
  have hc : p < 2^wide s := by
    have := (num_bounds (s:=s) 0 hq).2.2
    have : 0 < 2^(logSize s+logSize s) := by positivity
    omega
  have htotal := (ExactWord.const hc).plus hd (by
    intro z
    have := num_bounds z.1.1 hq
    have := num_bounds z.1.2 hq
    have : 0 < 2^(logSize s+logSize s) := by positivity
    unfold delta
    omega)
  have hl := ExactWord.field (fl s) (show logSize s ≤ wide s by unfold wide; omega)
  have hp := (htotal.below s).conjunction (hl.below 1)
  have hn := ((hd.below s).conjunction (htotal.test s)).conjunction (hl.test 1)
  exact (((hp.negate.conjunction hn.negate).negate).pair hn).mono (by unfold addBudget; omega)

theorem rawHeader_cost (hp : p = 8*q) (hq : ∃ k : ℕ, q = 2^k) (hs : p ≤ s) :
    Computes (rawHeader (s:=s) p q) (8000*(wide s+1)) := by
  have hqp : q ≤ s := by omega
  have hp' : ∃ k : ℕ, p = 2^k := by
    obtain ⟨k,hk⟩ := hq
    exact ⟨3+k,by rw [hp,hk,pow_add]; rfl⟩
  have hroom : 2^wide s = 2^(logSize s+logSize s)*8 := pow_add _ _ _
  have hpos : 0 < 2^(logSize s+logSize s) := by positivity
  have hc : s < 2^wide s := by
    have := (num_bounds (s:=s) 0 hqp).2.2
    omega
  have ha := scale_cost (fa s) hq hqp
  have hb := scale_cost (fb s) hq hqp
  have hl := scale_cost (fl s) hp' hs
  have hi := ExactWord.field (fi s) (show logSize s ≤ wide s by unfold wide; omega)
  have hj := ExactWord.field (fj s) (show logSize s ≤ wide s by unfold wide; omega)
  have hd : ExactWord (wide s) (delta (s:=s) q) (addBudget (wide s)) := by
    simpa only [zero_add] using ha.plus hb (by
      intro z
      have := num_bounds z.1.1 hqp
      have := num_bounds z.1.2 hqp
      omega)
  have hflag := flags_cost hs hqp hd
  have hshift := ((ExactWord.const hc).sub hd).plus hl (by
    intro z
    have := num_bounds z.2.1 hs
    omega)
  have hij := hi.plus hj (by
    intro z
    have := num_bounds z.2.2.1 hqp
    have := num_bounds z.2.2.2 hqp
    omega)
  have he := (hshift.sub hij).truncate (logSize s+2)
  have hx := (hi.plus ha (by
    intro z
    have := num_bounds z.2.2.1 hqp
    have := num_bounds z.1.1 hqp
    omega)).truncate (logSize s)
  have hy := (hj.plus hb (by
    intro z
    have := num_bounds z.2.2.2 hqp
    have := num_bounds z.1.2 hqp
    omega)).truncate (logSize s)
  have h₀ := Computes.proj (Projection.const (A:=Padded s) true)
  exact (h₀.pair (hflag.pair (he.pair (hx.pair hy)))).mono (by unfold addBudget; omega)

theorem header_cost_dyadic (hp : p = 8*q) (hq : ∃ k : ℕ, q = 2^k) (hs : p ≤ s) :
    Computes (header (s:=s) p q) (36000*(logSize s+1)) := by
  rw [header_eq]
  refine (controlled_value (live_cost s p q) (rawHeader_cost hp hq hs) (zeros _)).mono ?_
  simp only [Header,width_prod,width_word,width_bool,wide]
  omega

theorem header_cost (hp : p = 8*q) (hq : q = paperWidth s) (hs : p ≤ s) :
    Computes (header (s:=s) p q) (36000*(logSize s+1)) :=
  header_cost_dyadic hp ⟨_,hq⟩ hs

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
