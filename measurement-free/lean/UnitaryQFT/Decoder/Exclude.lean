import UnitaryQFT.Decoder.Rejoin
import UnitaryQFT.Decoder.SortHistogram

/-! Cancel records naming the same position in two lists. A conflict
may occur within a color or across different colors. Testing the
second case uses the same routing circuit as majority voting. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical symmDiff
variable {u t k : ℕ} {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}

abbrev Lists (P : Partitions I) (u : ℕ) := Banks P u × Banks P u

def mixed (c : Color) (z : Lists P u) (j : Place P u) :=
  if j.1 = c then z.1 j else z.2 j

theorem mixed_proj (c : Color) : Projection (mixed (P:=P) (u:=u) c) := by
  rintro ⟨j,b⟩
  by_cases h : j.1 = c
  · exact .inr ⟨Sum.inl (j,b),fun x => by simp [mixed,h]⟩
  · exact .inr ⟨Sum.inr (j,b),fun x => by simp [mixed,h]⟩

abbrev Test (u : ℕ) := Rec u × Rec u × (Color → Bool)

def clear (c : Color) (z : Test u) : Bool :=
  (z.1.1 && !(z.2.1.1 && decide (z.1.2 = z.2.1.2))) &&
    decide (∀ d, d ≠ c → z.2.2 d = false)

def surviving (c : Color) (z : Test u) : Rec u :=
  if clear c z then z.1 else zeros _

theorem surviving_cost (c : Color) :
    Computes (surviving (u:=u) c) (301000*(1+8*u)) := by
  have hp : Projection (fun z : Test u => z.2.1) := Projection.fst.comp Projection.snd
  have ha := compare_cost.pre (projPair
    (Projection.snd.comp (Projection.fst (A:=Rec u))) (Projection.snd.comp hp))
  have hb := (Computes.proj (Projection.fst.comp hp)).conjunction ha
  have hc := (Computes.proj (Projection.fst.comp Projection.fst)).conjunction hb.negate
  have hd := hc.conjunction ((truth (fun y => decide (∀ d, d ≠ c → y d = false))).pre
    (Projection.snd.comp Projection.snd))
  have he : Computes (fun z : Bool × Rec u => if z.1 then z.2 else zeros (Rec u))
      (width (Rec u)*180) := Sort.choose_cost Projection.fst Projection.snd (Projection.const _)
  apply ((hd.pair (.proj Projection.fst)).seq he).mono
  simp only [Rec,Full,Bits,width_prod,width_array,width_bool,Fintype.card_fin]
  omega

def excludeList (z : Lists P u) (j : Place P u) : Rec u :=
  surviving j.1 (z.1 j,z.2 j,tally P u (mixed j.1 z) j)

theorem exclude_cost (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    Computes (excludeList (P:=P) (u:=u)) (27000000 * price I u) := by
  let f (z : Lists P u) (c : Color) := tally P u (mixed c z)
  have hc := Computes.assemble (f:=f) (fun c => (tally_cost hg).pre (mixed_proj c))
  rw [show Fintype.card Color = 9 by simp [Color]] at hc
  let X := Lists P u × (Color → Place P u → Color → Bool)
  let a (z : X) (j : Place P u) := surviving j.1 (z.1.1 j,z.1.2 j,z.2 j.1 j)
  have ha (j : Place P u) : Computes (fun z => a z j) (301000*(1+8*u)) :=
    (surviving_cost j.1).pre (projPair ((Sort.get_proj j).comp (Projection.fst.comp Projection.fst))
      (projPair ((Sort.get_proj j).comp (Projection.snd.comp Projection.fst))
        ((Sort.get_proj j).comp ((Sort.get_proj j.1).comp Projection.snd))))
  apply (((Computes.proj (Projection.self _)).pair hc).seq (Computes.assemble (f:=a) ha)).mono
  have h := Nat.mul_le_mul (place_count hs) (Nat.mul_le_mul_left 301000
    (Nat.le_self_pow (by decide : (3:ℕ) ≠ 0) (1+8*u)))
  rw [show 9*rows I u * (301000*(1+8*u)^3) = 2709000 * price I u by unfold price; ring] at h
  omega

theorem exclude_names (x y : Banks P u) (c : Color) (i : I) :
    names (excludeList (x,y)) c i ↔ names x c i ∧ ∀ d, ¬ names y d i := by
  let j := home P u c i
  let z : Test u := (x j,y j,tally P u (mixed c (x,y)) j)
  have hn : ¬ accepts (zeros (Rec u)) (P.addr u c i) := by simp [accepts,Rec]
  change accepts (if clear c z then x j else zeros _) _ ↔ _
  by_cases hx : names x c i
  · have hm : names (mixed c (x,y)) c i := by simpa [names,mixed,home] using hx
    have hh (d : Color) (hd : d ≠ c) : z.2.2 d = true ↔ names y d i := by
      change samePlace P u c d (mixed c (x,y)) (P.groupOf u c i) = true ↔ _
      rw [samePlace_eq hm d]
      simp [names,mixed,home,hd]
    have hc : (z.2.1.1 && decide (z.1.2 = z.2.1.2)) = true ↔ names y c i := by
      simp only [z,j,Bool.and_eq_true,decide_eq_true_eq,hx.2]
      exact and_congr_right (fun _ => eq_comm)
    have he : clear c z = true ↔ ∀ d, ¬ names y d i := by
      simp only [clear,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',Bool.eq_false_iff,
        show z.1.1 = true from hx.1,true_and]
      constructor
      · rintro ⟨hl,hr⟩ d
        by_cases hd : d = c
        · exact hd.symm ▸ fun ht => hl (hc.mpr ht)
        exact fun h => hr d hd ((hh d hd).mpr h)
      · exact fun h => ⟨fun h₀ => h c (hc.mp h₀),fun d hd => fun ht => h d ((hh d hd).mp ht)⟩
    split
    next ht => exact iff_of_true hx ⟨hx,he.mp ht⟩
    next ht => exact iff_of_false hn (fun h => ht (he.mpr h.2))
  · split <;> first | exact iff_of_false hn (fun h => hx h.1) | exact iff_of_false hx (fun h => hx h.1)

theorem exclude_eq (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {S T : Finset I} {a b : I → Color} (h : P.Fits u S a) (k : P.Fits u T b) :
    excludeList (record P u (P.store u S a),record P u (P.store u T b)) =
      record P u (P.store u (S \ T) a) := by
  apply banks_ext hs _ (blank_record _)
  · intro c i
    rw [exclude_names,names_store h,names_store (fits_restrict h sdiff_subset (fun _ _ => rfl))]
    simp only [names_store k,mem_sdiff]
    exact ⟨fun ⟨⟨hi,ha⟩,he⟩ => ⟨⟨hi,fun ht => he (b i) ⟨ht,rfl⟩⟩,ha⟩,
      fun ⟨⟨hi,ht⟩,ha⟩ => ⟨⟨hi,ha⟩,fun _ hh => ht hh.1⟩⟩
  · intro j
    simp only [excludeList,surviving]
    split
    next => exact blank_record _ j
    next => exact fun _ => rfl

end UnitaryQFT.Voting.Grid
