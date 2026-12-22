import HexagonV2.Arithmetic.Threshold

/-!
# Comparing two long words in logarithmic depth

Return both the strict comparison and the equality bit. When the high
halves agree, the comparison of the low halves settles the result.
-/

noncomputable section
namespace HexagonV2.Arithmetic
open LinearQFT LinearQFT.Circuit Finset Matrix HexagonV2.Physical
variable {s n a b k c d g h : ℕ}

abbrev Verdict := Bool × Bool

def verdict (z : Word s × Word s) : Verdict :=
  (decide (z.1.val < z.2.val),decide (z.1.val = z.2.val))

def combine (p : Verdict × Verdict) : Verdict :=
  (p.1.1 || (p.1.2 && p.2.1),p.1.2 && p.2.2)

theorem compare_join (x y : Word n) (u v : Word s) :
    verdict (joinWord x u,joinWord y v) = combine (verdict (x,y),verdict (u,v)) := by
  have hu := ZMod.val_lt u
  have hv := ZMod.val_lt v
  rcases Nat.lt_trichotomy x.val y.val with h|h|h
  · have hh := Nat.mul_le_mul_right (2^s) h
    rw [Nat.succ_mul] at hh
    have e : x.val*2^s+u.val < y.val*2^s+v.val := by omega
    simp [verdict,combine,e,e.ne,h,h.ne]
  · simp [verdict,combine,h]
  · have hh := Nat.mul_le_mul_right (2^s) h
    rw [Nat.succ_mul] at hh
    have e : y.val*2^s+v.val < x.val*2^s+u.val := by omega
    simp [verdict,combine,e.ne',h.ne',h.not_gt,e.not_gt]

theorem two_comparisons {m : ℕ} (h : Computes (verdict (s:=m)) g d)
    (hc : Computes combine a b) :
    Computes (verdict (s:=m+m)) (g+g+a) (d+b) := by
  have hw := ((Wiring.join m m).symm.prod (Wiring.join m m).symm).trans (Wiring.zip _ _ _ _)
  have he := ((h.tensor h).input hw).seq hc
  rw [max_self] at he
  apply he.change
  rintro ⟨x,y⟩
  obtain ⟨⟨u,v⟩,rfl⟩ := (joinEquiv m m).surjective x
  obtain ⟨⟨i,j⟩,rfl⟩ := (joinEquiv m m).surjective y
  change combine (verdict (((joinEquiv m m).symm (joinEquiv m m (u,v))).1,
    ((joinEquiv m m).symm (joinEquiv m m (i,j))).1),
    verdict (((joinEquiv m m).symm (joinEquiv m m (u,v))).2,
    ((joinEquiv m m).symm (joinEquiv m m (i,j))).2)) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  exact (compare_join u i v j).symm

theorem comparison_tree :
    ∃ c : ℕ, ∀ k, Computes (verdict (s:=2^k)) ((2*2^k-1)*c) ((k+1)*c) := by
  obtain ⟨g,hg⟩ := Local.of_fun (verdict (s:=1))
  obtain ⟨d,hd⟩ := Local.of_fun combine
  refine ⟨g+d,fun k => ?_⟩
  induction k with
  | zero =>
    simp only [pow_zero]
    exact hg.mono (by omega) (by omega)
  | succ k ih =>
    rw [pow_succ,mul_two (2^k)]
    have he : 2*(2^k+2^k)-1 = (2*2^k-1)+(2*2^k-1)+1 := by
      have := Nat.lt_two_pow_self (n:=k)
      omega
    exact (two_comparisons ih hd).mono (by rw [he]; ring_nf; omega) (by ring_nf; omega)

end HexagonV2.Arithmetic
