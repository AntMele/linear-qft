import UnitaryQFT.Decoder.GridVote

/-! A constant-size truth table chooses the first proposing color.
The same circuit with a different threshold handles singleton proposals
during reconstruction. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {P : Partitions I} {c d : Color}

theorem truth (f : (Color → Bool) → Bool) : Computes f 300000 := by
  let T := Color → Bool
  let test (x : T) (y : T) := !(x = y ∧ f y = true)
  have hc (y : T) : Computes (fun x => test x y) (9*56+5) := by
    by_cases h : f y = true
    · have hp (j : Color) : Projection (fun x : T => x j) :=
        fun p => .inr ⟨(j,p),fun _ => rfl⟩
      have hh (j : Color) : Computes (fun x : T => decide (x j = y j)) 5 := by
        cases y j
        · simpa using (Computes.proj (hp j)).negate
        · simpa using (Computes.proj (hp j)).mono (by decide : 0 ≤ 5)
      have hd := (Computes.every (f:=fun x : T => fun j => decide (x j = y j)) hh).negate
      rw [show Fintype.card Color = 9 by simp [Color]] at hd
      convert hd using 1
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [test,h,and_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      exact not_congr funext_iff
    · simpa [test,h] using
        (Computes.proj (Projection.const (A:=T) true)).mono (by decide : 0 ≤ 9*56+5)
  have hd := (Computes.every (f:=test) hc).negate
  have ht : Fintype.card T = 512 := by simp [T,Color]
  rw [ht] at hd
  convert hd.mono (by decide : _ ≤ 300000) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [test]

def choose (k : ℕ) (c : Color) (x : Color → Bool) : Bool :=
  let S := univ.filter (fun d => x d)
  decide (x c = true ∧ k ≤ S.card ∧ least S = c)

def keep (k : ℕ) (c : Color) (x : Rec u × (Color → Bool)) :=
  if choose k c x.2 then x.1 else zeros (Rec u)

theorem keep_cost (k : ℕ) (c : Color) :
    Computes (keep (u:=u) k c) (300000+(1+8*u)*180) := by
  have hh := (Computes.proj (Projection.fst (A:=Rec u))).pair
    ((truth (choose k c)).pre Projection.snd)
  have hu : Computes (fun z : Rec u × Bool => if z.2 then z.1 else zeros (Rec u))
      (width (Rec u)*180) :=
    Sort.choose_cost Projection.snd Projection.fst (Projection.const _)
  have hf := hh.seq hu
  simp only [Rec,Full,Bits,width_prod,width_array,width_bool,Fintype.card_fin,
    mul_one,zero_add] at hf
  exact hf

def decideBank (k : ℕ) (z : Banks P u) (j : Place P u) : Rec u :=
  keep k j.1 (z j,tally P u z j)

def candidates (z : Banks P u) (i : I) := univ.filter (fun c => names z c i)

theorem names_decide (k : ℕ) (z : Banks P u) (c : Color) (i : I) :
    names (decideBank k z) c i ↔ names z c i ∧
      k ≤ (candidates z i).card ∧ least (candidates z i) = c := by
  change accepts (if choose k c (tally P u z (home P u c i)) then z (home P u c i)
      else zeros (Rec u)) _ ↔ _
  have hn : ¬ accepts (zeros (Rec u)) (P.addr u c i) := by simp [accepts,Rec]
  by_cases hi : names z c i
  · have hs : univ.filter (fun d => tally P u z (home P u c i) d) = candidates z i := by
      exact filter_congr (fun d _ => samePlace_eq hi d)
    have hc : tally P u z (home P u c i) c = true := (samePlace_eq hi c).mpr hi
    simp only [choose,hc,hs,true_and,decide_eq_true_eq,hi]
    split <;> first | exact iff_of_true hi (by assumption) | exact iff_of_false hn (by assumption)
  · rw [iff_false_intro hi,false_and]
    split
    · exact iff_false_intro hi
    · exact iff_false_intro hn

theorem decide_zero (k : ℕ) (z : Banks P u) (j : Place P u)
    (h : (decideBank k z j).1 ≠ true) : decideBank k z j = zeros _ := by
  unfold decideBank keep at *
  split
  next hh =>
    have hv := (of_decide_eq_true hh).1
    have hz : (z j).1 = true := by simpa [tally,samePlace] using hv
    exact False.elim (h (by rw [if_pos hh]; exact hz))
  next => rfl

theorem place_count (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Fintype.card (Place P u) ≤ 9*rows I u := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : Color, rows I u := by
      apply sum_le_sum
      intro c _
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(bits u))).mpr
      rw [← P.layer_count c (hs c)]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by unfold bits;omega))
    _ = _ := by simp [Color]

theorem decide_cost (k : ℕ) (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (decideBank (P:=P) (u:=u) k) (5400000 * price I u) := by
  let X := Banks P u × (Place P u → Color → Bool)
  let f (z : X) (j : Place P u) := keep k j.1 (z.1 j,z.2 j)
  have hh (j : Place P u) : Computes (fun z => f z j) (300000+(1+8*u)*180) :=
    (keep_cost k j.1).pre
      (projPair ((Sort.get_proj j).comp Projection.fst) ((Sort.get_proj j).comp Projection.snd))
  have he := ((Computes.proj (Projection.self _)).pair (tally_cost hg)).seq
    (Computes.assemble (f:=f) hh)
  apply he.mono
  rw [Nat.zero_add]
  have hc : 300000+(1+8*u)*180 ≤ 300180 * (1+8*u)^3 := by
    have := Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)
    omega
  have hl := Nat.mul_le_mul (place_count hs) hc
  rw [show 9*rows I u * (300180 * (1+8*u)^3) = 2701620 * price I u by unfold price;ring] at hl
  omega

end UnitaryQFT.Voting.Grid
