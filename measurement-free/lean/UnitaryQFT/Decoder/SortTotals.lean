import UnitaryQFT.Decoder.SortScan

/-! The reverse scan in Appendix F returns the exact count and the
bitwise XOR of valid addresses in each destination column. A count
uses q+1 bits, since all 2^q rows can select a single column. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding Finset
variable {q t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

abbrev Address (t : ℕ) := Fin t → Word 1
abbrev Total (q t : ℕ) := Word (q+1) × Address t
abbrev Request (q t : ℕ) := Word q × Bool × Address t

theorem total_add (q t : ℕ) :
    Computes (fun z : Total q t × Total q t => z.1+z.2)
      (addBudget (q+1) + t*addBudget 1) := by
  have hc : Computes (fun z : Total q t × Total q t => z.1.1 + z.2.1) (addBudget (q+1)) :=
    sum_words (Projection.fst.comp Projection.fst) (Projection.fst.comp Projection.snd)
  have ha : Computes (fun z : Total q t × Total q t => fun j => z.1.2 j + z.2.2 j)
      (t*addBudget 1) := by
    rw [show t*addBudget 1 = Fintype.card (Fin t) * addBudget 1 by rw [Fintype.card_fin]]
    apply Computes.assemble (Y:=Word 1) (I:=Fin t)
    intro j
    exact sum_words ((get_proj j).comp (Projection.snd.comp Projection.fst))
      ((get_proj j).comp (Projection.snd.comp Projection.snd))
  exact hc.pair ha

def contribution (z : Request q t) : Word q × Total q t :=
  (z.1,if z.2.1 then (1,z.2.2) else 0)

def totals (x : I → Request q t) := collect (contribution ∘ x)

theorem totals_cost (t : ℕ) (hi : Fintype.card I = 2^q) :
    Computes (totals (I:=I) (q:=q) (t:=t))
      (24000 * 2^q * (q+1)^2 * (q+1+t)) := by
  have hc : Computes (contribution (q:=q) (t:=t)) (width (Total q t)*180) := by
    have hm : Projection (fun z : Request q t => ((1 : Word (q+1)),z.2.2)) :=
      projPair (Projection.const _) (Projection.snd.comp Projection.snd)
    exact ((Computes.proj Projection.fst).pair (choose_cost
      (Projection.fst.comp Projection.snd) hm (Projection.const 0))).mono (by unfold Total;omega)
  have ha : Computes (fun x : I → Request q t => contribution ∘ x)
      (Fintype.card I * (width (Total q t)*180)) :=
    Computes.assemble (fun i => hc.pre (get_proj i))
  refine (ha.seq (collect_cost (total_add q t) hi)).mono ?_
  simp only [Total,Address,width_prod,width_word,width_array,Fintype.card_fin,hi,addBudget,
    pow_succ _ q]
  generalize 2^q = n
  ring_nf
  gcongr <;> omega

def matched (x : I → Request q t) (a : Word q) :=
  univ.filter (fun i => (x i).1 = a ∧ (x i).2.1 = true)

omit [DecidableEq I] in
theorem totals_eq (hi : Fintype.card I = 2^q) (x : I → Request q t) (a : Word q) :
    (totals x a).1.val = (matched x a).card ∧
      (totals x a).2 = ∑ i ∈ matched x a, (x i).2.2 := by
  have he : totals x a = ∑ i ∈ matched x a, ((1 : Word (q+1)),(x i).2.2) := by
    simp only [totals,collect,matched,Function.comp_apply,contribution,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs <;> first | rfl | tauto
  have hc : (matched x a).card < 2^(q+1) := by
    apply lt_of_le_of_lt (card_le_univ _)
    rw [hi,pow_succ]
    have h : 0 < (2:ℕ)^q := by positivity
    omega
  rw [he,Prod.fst_sum,Prod.snd_sum,sum_const,nsmul_eq_mul,mul_one,ZMod.val_natCast,
    Nat.mod_eq_of_lt hc]
  exact ⟨rfl,rfl⟩

end UnitaryQFT.Voting.Sort
