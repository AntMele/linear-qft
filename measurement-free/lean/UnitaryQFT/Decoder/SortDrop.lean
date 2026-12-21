import UnitaryQFT.Decoder.SortHistogram

/-! Appendix F. At one scale, every bucket of count one proposes
its unique position. Retain the proposal of the first such color and
subtract the counts and locators of all retained proposals. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c : Color}

abbrev Table (P : Partitions I) (u : ℕ) := Place P u → Summary u

def onlyOne (z : Summary u) : Rec u :=
  (decide (z.1 = 1),packed z.2)

theorem onlyOne_cost (u : ℕ) : Computes (onlyOne (u:=u)) ((8*u+1)*61) := by
  have hp : Projection (fun z : Summary u => bitsEquiv (8*u+1) z.1) :=
    fun p => .inr ⟨.inl p.1,fun _ => rfl⟩
  have he := (compare_cost (n:=8*u+1)).pre
    (projPair hp (Projection.const (bitsEquiv (8*u+1) 1)))
  have ht := he.pair (Computes.proj (Projection.snd.comp (parity_proj u)))
  convert ht.mono (show _ ≤ (8*u+1)*61 by omega) using 1
  funext z
  simp [onlyOne,parity]

def singles (P : Partitions I) (u : ℕ) (z : Table P u) : Banks P u :=
  fun j => onlyOne (z j)

theorem singles_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (singles P u) (600 * price I u) := by
  have hc := Computes.assemble (f:=singles P u) (fun j => (onlyOne_cost u).pre (Sort.get_proj j))
  apply hc.mono
  have hh := Nat.mul_le_mul_right ((8*u+1)*61) (place_count hs)
  refine hh.trans ?_
  unfold price
  rw [show 9*rows I u * ((8*u+1)*61) = 549*(rows I u*(1+8*u)) by ring]
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  gcongr
  omega

theorem singles_names (S : Finset I) (i : I) (c : Color) :
    names (singles P u (counts P u S)) c i ↔ i ∈ S ∧ c ∈ P.isolated u S i := by
  let j := home P u c i
  have he : (counts P u S j).1 = 1 ↔ (S ∩ P.bucket u c i).card = 1 := by
    have hh : (1 : Word (8*u+1)).val = 1 := by
      rw [show (1 : Word (8*u+1)) = ((1 : ℕ) : Word (8*u+1)) by simp,
        ZMod.val_natCast,Nat.mod_eq_of_lt (by
        exact Nat.one_lt_two_pow (by omega))]
    rw [← (ZMod.val_injective _).eq_iff,hh,(counts_exact P u S j).1]
    rfl
  change accepts (onlyOne (counts P u S j)) (P.addr u c i) ↔ _
  rw [accepts,onlyOne]
  simp only [decide_eq_true_eq,he,(counts_exact P u S j).2]
  change ((S ∩ P.bucket u c i).card = 1 ∧
    packed (∑ l ∈ S ∩ P.bucket u c i, P.addr u c l) = packed (P.addr u c i)) ↔ _
  constructor
  · rintro ⟨hc,ha⟩
    obtain ⟨k,hk⟩ := card_eq_one.mp hc
    rw [hk,sum_singleton] at ha
    have hm := mem_inter.mp (show k ∈ S ∩ P.bucket u c i by simp [hk])
    have hv : i = k := P.unique _ _ _ _ hm.2
      (funext fun l => Locate.bit_inj (congrFun ha.symm l))
    subst k
    refine ⟨hm.1,mem_sdiff.mpr ⟨mem_univ _,fun h => ?_⟩⟩
    obtain ⟨l,hl,hn,hs⟩ := (mem_filter.mp h).2
    exact hn (mem_singleton.mp (hk ▸ mem_inter.mpr ⟨hs,hl⟩))
  · rintro ⟨hi,hc⟩
    have hk : S ∩ P.bucket u c i = {i} := by
      ext k
      rw [mem_inter,mem_singleton]
      constructor
      · rintro ⟨hs,hb⟩
        by_contra hn
        exact (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨mem_univ _,k,hb,hn,hs⟩)
      · rintro rfl
        exact ⟨hi,P.mem _ _ _⟩
    simp [hk]

omit [Fintype I] in
theorem isolated_fit (P : Partitions I) (u : ℕ) (S : Finset I) :
    P.Fits u (S \ P.leftOver u S) (fun i => least (P.isolated u S i)) := by
  intro i hi j hj _ hb
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
  have hm := least_mem (S:=P.isolated u S i) (nonempty_iff_ne_empty.mpr
    (fun h => hn (mem_filter.mpr ⟨hs,h⟩)))
  by_contra he
  exact (mem_sdiff.mp hm).2 (mem_filter.mpr ⟨mem_univ _,j,hb,Ne.symm he,(mem_sdiff.mp hj).1⟩)

def retain (P : Partitions I) (u : ℕ) (z : Table P u) :=
  decideBank 1 (singles P u z)

theorem retain_eq (P : Partitions I) (u : ℕ) (S : Finset I)
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    retain P u (counts P u S) =
      record P u (P.store u (S \ P.leftOver u S) (fun i => least (P.isolated u S i))) := by
  apply banks_ext hs (decide_zero _ _) (blank_record _)
  intro c i
  rw [names_decide,names_store (isolated_fit P u S),singles_names,mem_sdiff]
  by_cases hi : i ∈ S
  · have hh : candidates (singles P u (counts P u S)) i = P.isolated u S i := by
      ext d
      simp only [candidates,mem_filter,mem_univ,true_and,singles_names,hi]
    rw [hh]
    simp only [hi,true_and,leftOver,mem_filter,← nonempty_iff_ne_empty]
    refine ⟨fun h => ⟨card_pos.mp h.2.1,h.2.2⟩,fun ⟨h,he⟩ => ⟨?_,card_pos.mpr h,he⟩⟩
    rw [← he]
    exact least_mem h
  simp [hi]

def drop (P : Partitions I) (u : ℕ) (z : Table P u) : Banks P u × Table P u :=
  let r := retain P u z
  (r, z - histogram P u r)

theorem drop_eq (P : Partitions I) (u : ℕ) (S : Finset I)
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    drop P u (counts P u S) =
      (record P u (P.store u (S \ P.leftOver u S) (fun i => least (P.isolated u S i))),
        counts P u (P.leftOver u S)) := by
  have he : counts P u ((S \ P.leftOver u S) ∪ P.leftOver u S) =
      counts P u (S \ P.leftOver u S) + counts P u (P.leftOver u S) :=
    counts_add P u sdiff_disjoint
  rw [sdiff_union_of_subset (show P.leftOver u S ⊆ S from filter_subset _ _)] at he
  simp only [drop,retain_eq P u S hs,histogram_eq (isolated_fit P u S)]
  rw [he,add_sub_cancel_left]

theorem subSummary_cost (u : ℕ) :
    Computes (fun z : Summary u × Summary u => z.1-z.2) (200*(1+8*u)) := by
  have hc : Computes (fun z : Summary u × Summary u => z.1.1 - z.2.1) (93*(8*u+1)+2) :=
    (difference_compute (8*u+1)).pre
      (projPair (Projection.fst.comp Projection.fst) (Projection.fst.comp Projection.snd))
  have ha : Computes (fun z : Summary u × Summary u => fun j => z.1.2 j - z.2.2 j)
      (8*u*(93*1+2)) := by
    rw [show 8*u*(93*1+2) = Fintype.card (Fin (8*u)) * (93*1+2) by rw [Fintype.card_fin]]
    apply Computes.assemble (Y:=Word 1) (I:=Fin (8*u))
    intro j
    exact (difference_compute 1).pre
      (projPair ((Sort.get_proj j).comp (Projection.snd.comp Projection.fst))
        ((Sort.get_proj j).comp (Projection.snd.comp Projection.snd)))
  exact (hc.pair ha).mono (by omega)

theorem subTable_cost (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (fun z : Table P u × Table P u => z.1-z.2) (1800 * price I u) := by
  let f (z : Table P u × Table P u) (j : Place P u) := z.1 j - z.2 j
  have hc := Computes.assemble (f:=f) (fun j => (subSummary_cost u).pre
    (projPair ((Sort.get_proj j).comp Projection.fst) ((Sort.get_proj j).comp Projection.snd)))
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  have hh := Nat.mul_le_mul (place_count hs) (Nat.mul_le_mul_left 200 hp)
  rw [show 9*rows I u * (200*(1+8*u)^3) = 1800*price I u by unfold price; ring] at hh
  exact hc.mono hh

theorem drop_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (drop P u) (11000000 * price I u) := by
  have hr := (singles_cost hs).seq (decide_cost 1 hg hs)
  have h₀ := (Computes.proj (Projection.self _)).pair hr
  have h₁ := ((Computes.proj Projection.fst).pair
    ((histogram_cost hg hs).pre (Projection.snd (A:=Table P u)))).seq (subTable_cost hs)
  exact (h₀.seq ((Computes.proj Projection.snd).pair h₁)).mono (by omega)

end UnitaryQFT.Voting.Grid
