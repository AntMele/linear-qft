import UnitaryQFT.Decoder.SortGather
import UnitaryQFT.Decoder.GridState

/-! Appendix F. Combining the messages from all nine colors gives
the counts and locators of the proposed positions in all buckets.
The proof also covers singleton arrays and empty batches. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {c d : Color}

def localTotal (z : Rec u) : Summary u :=
  if z.1 then (1,unpack z.2) else 0

theorem localTotal_cost (u : ℕ) :
    Computes (localTotal (u:=u)) (360*(1+8*u)) := by
  have hp : Projection (fun z : Rec u => ((1 : Word (8*u+1)),unpack z.2)) :=
    projPair (Projection.const _) ((unpack_proj u).comp Projection.snd)
  apply (Sort.choose_cost Projection.fst hp (Projection.const 0)).mono
  simp only [Sort.Address,width_prod,width_word,width_array,Fintype.card_fin]
  omega

theorem summary_self (hs : ∀ i, (P.bucket u c i).card = 2^(8*u))
    (x : Bank P u c) (k : P.Layers u c) :
    summary P u c c x k = localTotal (x k) := by
  obtain ⟨⟨j,hj⟩,he⟩ := (P.address c hs k).surjective (unpack (x k).2)
  change P.addr u c j = unpack (x k).2 at he
  rw [summary,sum_eq_single j]
  · have hg := in_bucket.mpr hj
    simp only [proposed,accepts,hg,true_and,he,packed_unpack,and_true,localTotal]
  · intro i _ hne
    refine if_neg fun ⟨hg,hi⟩ => hne ?_
    have hm : j ∈ P.bucket u c i := by
      change j ∈ (P.groupOf u c i).val
      rwa [hg]
    have ha := hi.2
    rw [hg] at ha
    exact P.unique _ _ _ _ hm (by rw [he,ha,unpack_packed])
  · simp

theorem transfer_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) (c d : Color) :
    Computes (summary P u c d) (64000 * price I u) := by
  by_cases h : c = d
  · subst d
    have hc : Computes (fun x : Bank P u c => fun j => localTotal (x j))
        (Fintype.card (P.Layers u c) * (360*(1+8*u))) :=
      Computes.assemble (fun j => (localTotal_cost u).pre (Sort.get_proj j))
    rw [show summary P u c c = _ from funext fun x => funext (summary_self (hs c) x)]
    apply hc.mono
    have hcard : Fintype.card (P.Layers u c) ≤ rows I u := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(bits u))).mpr
      rw [← P.layer_count c (hs c)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))
    unfold price
    rw [mul_left_comm 64000]
    apply Nat.mul_le_mul hcard
    have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
    omega
  obtain ⟨G⟩ := hg c d h
  have hc := G.summary_cost
  rw [rowCount,mul_left_comm] at hc
  exact hc

def histogram (P : Partitions I) (u : ℕ) (z : Banks P u) (j : Place P u) :=
  ∑ c, summary P u c j.1 (get P u c z) j.2

def distribution (P : Partitions I) (u : ℕ) (z : Banks P u)
    (j : Place P u × Color) :=
  summary P u j.2 j.1.1 (get P u j.2 z) j.1.2

def pad (P : Partitions I) (u : ℕ) (d : Color) (z : P.Layers u d → Summary u)
    (j : Place P u) :=
  if he : j.1 = d then z (he ▸ j.2) else 0

theorem pad_proj (P : Partitions I) (u : ℕ) (d : Color) :
    Projection (pad P u d) := by
  rintro ⟨⟨a,k⟩,b⟩
  by_cases h : a = d
  · subst a
    exact .inr ⟨(k,b),fun _ => by simp [pad]⟩
  exact .inl ⟨atBit (0 : Summary u) b,fun z => by simp [pad,h]⟩

theorem distribution_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (distribution P u) (5184000 * price I u) := by
  let f (z : Banks P u) (w : Color × Color) :=
    pad P u w.2 (summary P u w.1 w.2 (get P u w.1 z))
  have hh (w : Color × Color) : Computes (fun z => f z w) (64000 * price I u) :=
    ((transfer_cost hg hs _ _).pre (get_proj P u _)).map (pad_proj P u _)
  have hp : Projection (fun z : Color × Color → Place P u → Summary u =>
      fun j : Place P u × Color => z (j.2,j.1.1) j.1) :=
    fun p => .inr ⟨((p.1.2,p.1.1.1),p.1.1,p.2),fun _ => rfl⟩
  have hc := (Computes.assemble (f:=f) hh).map hp
  rw [show Fintype.card (Color × Color) = 81 by simp [Color]] at hc
  convert hc.mono (show _ ≤ 5184000 * price I u by omega) using 1
  funext z p
  simp [distribution,f,pad]

theorem histogram_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (histogram P u) (5220000 * price I u) := by
  let e (j : Place P u × Color) := j.1
  have hc := (distribution_cost hg hs).seq (groupSum_cost (Sort.total_add (8*u) (8*u)) e univ)
  have he (z : Banks P u) : groupSum e univ (distribution P u z) = histogram P u z := by
    funext j
    rw [groupSum,Fintype.sum_prod_type,sum_comm]
    simp only [e,sum_ite_eq',mem_univ,ite_true,distribution,histogram]
  simp only [he,card_univ,Fintype.card_prod,show Fintype.card Color = 9 by simp [Color]] at hc
  apply hc.mono
  have hp := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
  have hb : addBudget (8*u+1)+8*u*addBudget 1 ≤ 400*(1+8*u)^3 := by unfold addBudget;omega
  have hh := Nat.mul_le_mul (Nat.mul_le_mul_right 9 (place_count hs)) hb
  rw [show 9*rows I u *9*(400*(1+8*u)^3) = 32400*price I u by unfold price;ring] at hh
  omega

def counts (P : Partitions I) (u : ℕ) (E : Finset I) (j : Place P u) : Summary u :=
  ∑ i ∈ E ∩ j.2.val, ((1 : Word (8*u+1)),P.addr u j.1 i)

theorem counts_add (P : Partitions I) (u : ℕ) {E F : Finset I} (h : Disjoint E F) :
    counts P u (E ∪ F) = counts P u E + counts P u F := by
  funext j
  rw [Pi.add_apply,counts,counts,counts,union_inter_distrib_right]
  exact sum_union (h.mono (inter_subset_left) (inter_subset_left))

theorem counts_exact (P : Partitions I) (u : ℕ) (E : Finset I) (j : Place P u) :
    (counts P u E j).1.val = (E ∩ j.2.val).card ∧
    (counts P u E j).2 = ∑ i ∈ E ∩ j.2.val, P.addr u j.1 i := by
  have hc : (E ∩ j.2.val).card < 2^(8*u+1) := by
    refine lt_of_le_of_lt (card_le_card inter_subset_right) ?_
    rw [← center_eq P u j]
    exact lt_of_le_of_lt (P.size _ _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [counts,Prod.fst_sum,Prod.snd_sum,sum_const,nsmul_eq_mul,mul_one,ZMod.val_natCast,
    Nat.mod_eq_of_lt hc]
  exact ⟨rfl,rfl⟩

theorem histogram_eq {E : Finset I} {a : I → Color} (fit : P.Fits u E a) :
    histogram P u (record P u (P.store u E a)) = counts P u E := by
  funext j
  have hh (c : Color) (i : I) :
      proposed P u c (get P u c (record P u (P.store u E a))) i ↔ i ∈ E ∧ a i = c :=
    names_store fit c i
  have he : E ∩ j.2.val = univ.filter (fun i => i ∈ E ∧ i ∈ j.2.val) := by ext; simp
  simp only [histogram,summary,counts,he,sum_filter,hh,in_bucket]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single (a i)]
  · simp [and_comm]
  · intro c _ hc
    exact if_neg fun h => hc h.2.2.symm
  · simp

def parity (z : Summary u) : Rec u := (bit z.1 0, packed z.2)

theorem parity_proj (u : ℕ) : Projection (parity (u:=u)) := by
  have hx : Projection (fun z : Summary u => bit z.1 0) :=
    fun _ => .inr ⟨.inl ⟨0,by omega⟩,fun _ => rfl⟩
  apply projPair hx
  rintro ⟨i,b⟩
  have he (a : Word 1) : Locate.toBit a = bit a 0 := by fin_cases a <;> rfl
  exact .inr ⟨.inr (i,(0 : Fin 1)),fun z => he (z.2 i)⟩

theorem parity_counts (P : Partitions I) (u : ℕ) (E : Finset I) (j : Place P u) :
    parity (counts P u E j) = state P u (P.checks E u) j := by
  have hh : P.checks E u j.1 (center P u j) =
      ∑ i ∈ E ∩ j.2.val, ((1 : ZMod 2),P.addr u j.1 i) := by
    rw [checks,center_eq,← sum_filter]
    congr 1
    ext; simp [and_comm]
  have hb (n : ℕ) : n.testBit 0 = Locate.toBit (n : ZMod 2) := by
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_zero,Locate.toBit,decide_eq_true_eq,decide_eq_true_eq,← (ZMod.val_injective 2).ne_iff,ZMod.val_natCast,ZMod.val_zero]
    omega
  obtain ⟨hc,ha⟩ := counts_exact P u E j
  rw [state,hh,parity,Locate.bits,Prod.fst_sum,Prod.snd_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [bit,hc,hb,ha]
  rfl

def update (P : Partitions I) (u : ℕ) (z : Banks P u) : Banks P u :=
  fun j => parity (histogram P u z j)

theorem update_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (update P u) (5220000 * price I u) := by
  have hp : Projection (fun z : Place P u → Summary u => fun j => parity (z j)) :=
    fun p => ((parity_proj u).comp (Sort.get_proj p.1)) p.2
  exact (histogram_cost hg hs).map hp

theorem update_eq {E : Finset I} {a : I → Color} (fit : P.Fits u E a) :
    update P u (record P u (P.store u E a)) = state P u (P.checks E u) := by
  funext j
  rw [update,histogram_eq fit,parity_counts]

end UnitaryQFT.Voting.Grid
