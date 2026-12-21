import UnitaryQFT.Encoding.GroupBitsLogic

/-! A bitonic sorting network for the records of Appendix F.
For each threshold we exclude four consecutive alternating witnesses.
The split into pairwise minima and maxima preserves this invariant. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
variable {n : ℕ}

def L (i : Fin n) : Fin (n+n) := ⟨i.val,by omega⟩
def R (i : Fin n) : Fin (n+n) := ⟨n+i.val,by omega⟩

theorem sides (i : Fin (n+n)) : (∃ j, i = L j) ∨ ∃ j, i = R j := by
  by_cases h : i.val < n
  · exact .inl ⟨⟨_,h⟩,rfl⟩
  · exact .inr ⟨⟨i.val-n,by omega⟩,Fin.ext (by simp [R];omega)⟩

def NoAlt (f : Fin n → Prop) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → f a → ¬f b → f c → ¬f d → False

def Cyclic (f : Fin n → Prop) := NoAlt f ∧ NoAlt (fun i => ¬f i)

theorem low_cyclic {f : Fin (n+n) → Prop} (h : Cyclic f) :
    Cyclic (fun i => f (L i) ∧ f (R i)) := by
  constructor
  · intro a b c d ab bc cd ha hb hc hd
    rcases not_and_or.mp hb with hb|hb <;> rcases not_and_or.mp hd with hd|hd
    · exact h.1 _ _ _ _ ab bc cd ha.1 hb hc.1 hd
    · exact h.1 _ _ _ _ ab bc (by simp only [Fin.lt_def,L,R];omega) ha.1 hb hc.1 hd
    · exact h.1 _ _ _ _ cd (by simp only [Fin.lt_def,L,R];omega) (by simp only [Fin.lt_def,R];omega) hc.1 hd ha.2 hb
    · exact h.1 _ _ _ _ (by simp only [Fin.lt_def,R];omega) (by simp only [Fin.lt_def,R];omega) (by simp only [Fin.lt_def,R];omega)
        ha.2 hb hc.2 hd
  · intro a b c d ab bc cd ha hb hc hd
    replace hb := not_not.mp hb
    replace hd := not_not.mp hd
    rcases not_and_or.mp ha with ha|ha <;> rcases not_and_or.mp hc with hc|hc
    · exact h.2 _ _ _ _ ab bc cd ha (not_not.mpr hb.1) hc (not_not.mpr hd.1)
    · exact h.2 _ _ _ _ ab (by simp only [Fin.lt_def,L,R];omega) (by simp only [Fin.lt_def,R];omega)
        ha (not_not.mpr hb.1) hc (not_not.mpr hd.2)
    · exact h.2 _ _ _ _ cd (by simp only [Fin.lt_def,L,R];omega) (by simp only [Fin.lt_def,R];omega)
        hc (not_not.mpr hd.1) ha (not_not.mpr hb.2)
    · exact h.2 _ _ _ _ (by simp only [Fin.lt_def,R];omega) (by simp only [Fin.lt_def,R];omega) (by simp only [Fin.lt_def,R];omega)
        ha (not_not.mpr hb.2) hc (not_not.mpr hd.2)

theorem high_cyclic {f : Fin (n+n) → Prop} (h : Cyclic f) :
    Cyclic (fun i => f (L i) ∨ f (R i)) := by
  have hh : Cyclic (fun i => ¬f i) := ⟨h.2,by simpa using h.1⟩
  obtain ⟨ha,hb⟩ := low_cyclic hh
  constructor
  · simpa only [← not_or, not_not] using hb
  · simpa only [not_or] using ha

theorem separated {f : Fin (n+n) → Prop} (h : Cyclic f) (i j : Fin n)
    (hi : f (L i) ∧ f (R i)) : f (L j) ∨ f (R j) := by
  by_contra! h'
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact h.1 _ _ _ _ hij (by simp only [Fin.lt_def,L,R];omega) (by simp only [Fin.lt_def,R];omega) hi.1 h'.1 hi.2 h'.2
  · exact h'.1 hi.1
  · exact h.2 _ _ _ _ hij (by simp only [Fin.lt_def,L,R];omega) (by simp only [Fin.lt_def,R];omega)
      h'.1 (not_not.mpr hi.1) h'.2 (not_not.mpr hi.2)

def Bitonic (v : Fin n → ℕ) := ∀ t : ℕ, Cyclic (fun i => t ≤ v i)

theorem peak {v : Fin (n+n) → ℕ} (hl : Monotone (fun i => v (L i)))
    (hr : Antitone (fun i => v (R i))) : Bitonic v := by
  have up (a b : Fin (n+n)) (ab : a < b) (hb : b.val < n) : v a ≤ v b :=
    hl (show (⟨a.val,by omega⟩ : Fin n) ≤ ⟨b.val,hb⟩ from ab.le)
  have down (a b : Fin (n+n)) (ab : a < b) (ha : n ≤ a.val) : v b ≤ v a := by
    rcases sides a with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides b with ⟨j,rfl⟩|⟨j,rfl⟩ <;>
      simp only [Fin.lt_def,L,R] at ab ha <;> first | omega | exact hr (show i ≤ j by omega)
  intro t
  constructor <;> intro a b c d ab bc cd ha hb hc hd
  · by_cases h : b.val < n
    · exact hb (ha.trans (up a b ab h))
    · exact hb (hc.trans (down b c bc (by omega)))
  · by_cases h : c.val < n
    · exact hc ((not_not.mp hb).trans (up b c bc h))
    · exact hc ((not_not.mp hd).trans (down c d cd (by omega)))

end UnitaryQFT.Voting.Sort
