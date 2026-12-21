import UnitaryQFT.Product.LabelGeometry
import UnitaryQFT.Product.LabelQuery

/-! Linear-size multiselection for the diagonal correction. We use two
rounds of block compaction in place of copying a block for each query.
After each compaction the new key addresses a block with exactly the
same contents. The requested order is preserved and repeated addresses
are allowed. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny
open LinearQFT LinearQFT.Circuit Encoding Peel

theorem readAt_linear : ∃ C : ℕ, ∀ {s q : ℕ}, q = paperWidth s → 2 ≤ s →
    Computes (readAt (s:=s) (q:=q)) (C*s) := by
  obtain ⟨C,hC⟩ := compactors
  refine ⟨max (5000000*C + 32000000000) (162464*65536^2),?_⟩
  intro s q hq hs
  by_cases hb : 16 ≤ Nat.log 2 (logSize s)
  · obtain ⟨a,b,c,h⟩ := shape hq hs hb
    obtain ⟨f,hf,he⟩ := hC (d:=3*b) h.room h.capacity h.lower
    obtain ⟨g,hg,hg'⟩ := hC (d:=2*b) h.room h.capacity (Nat.le_add_right c b)
    have h₁ := hf.pre (start_proj s (degree s q) a (3*b))
    have h₂ := hg.pre (refineKeys_proj b (2*b) (degree s q) c (3*b))
    have h₃ := finish_reads (2*b) (show degree s q ≤ 2^c by have := h.capacity; omega)
    convert ((h₁.seq h₂).seq h₃).mono ((h.cost C).trans
      (Nat.mul_le_mul_right s (le_max_left _ (162464*65536^2)))) using 1
    funext x
    rw [hg',refine_result (by omega : 3*b=b+2*b),he,start_result h.split]
  · have hl : logSize s < 2^16 :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (logSize s)).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    apply (readAt_lookup hq hs).mono
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right s ((Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega : logSize s+1 ≤ 65536) 2)).trans (le_max_right _ _))

/-- Once a reversible circuit samples the labels, all remaining
computations to evaluate the selected term have linear cost. -/
theorem sampler_linear :
    ∃ C : ℕ, ∀ {s p q t g : ℕ}, p = 8*q → q = paperWidth s → p ≤ s →
      ∀ {r : Word t → Option (Terms s p q)} {encode : Word t → Packed s q},
        Computes encode g → (∀ z, Encodes (r z) (encode z)) →
        (∀ j, |frequency r j - ‖amplitude j‖| ≤ 1/(2:ℝ)^(29*s)) →
        Sampler s p q (t+g+C*s) := by
  obtain ⟨B,hB⟩ := readAt_linear
  refine ⟨2*B+298580,?_⟩
  intro s p q t g hp hq hs r encode hc he hr
  have hn : 0 < q := by rw [hq,paperWidth];positivity
  obtain ⟨u,hu,v,f,hv,hf,hg⟩ := sampler_of_labels hp hq hs (hB hq (by omega)) hc he hr
  have h : t+g+2*(B*s)+298400*s+180 ≤ t+g+(2*B+298580)*s := by
    rw [add_mul _ 298580,mul_assoc 2 B]
    omega
  exact ⟨u,hu.trans h,v,f,hv,hf,hg.mono h⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny
