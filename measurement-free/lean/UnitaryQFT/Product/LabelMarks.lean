import UnitaryQFT.Product.LabelMove
import UnitaryQFT.Decoder.SortTotals

/-! Computing the marks. A block is marked as soon as any request
names it. Repetitions cost no extra space in the half-compactor. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {I : Type} [Fintype I] [DecidableEq I] {n a r : ℕ}

def hits (x : Fin n → Word a) (j : Word a) := decide (∃ i, x i = j)

def addresses (x : Fin n → Word a) (i : Fin (2^a)) : Request a 0 :=
  if h : i.val < n then (x ⟨_,h⟩,true,0) else (0,false,0)

theorem addresses_proj (n a : ℕ) : Projection (addresses (n:=n) (a:=a)) := by
  rintro ⟨i,j⟩
  have hh : Projection (fun x : Fin n → Word a => addresses x i) := by
    by_cases h : i.val < n
    · simp only [addresses,dif_pos h]
      exact projPair (get_proj _) (Projection.const _)
    · simp only [addresses,dif_neg h]
      exact Projection.const _
  exact hh j

theorem hits_cost (hn : n ≤ 2^a) :
    Computes (hits (n:=n) (a:=a)) (25000*2^a*(a+1)^3) := by
  have hc := (totals_cost 0 (Fintype.card_fin (2^a))).pre (addresses_proj n a)
  have ht := Computes.assemble (f:=fun y : Word a → Total a 0 =>
    fun j => decide (1 ≤ (y j).1.val)) (fun j => (Computes.threshold (a+1) 1).pre
      (Projection.fst.comp (get_proj j)))
  convert (hc.seq ht).mono (show _ ≤ 25000*2^a*(a+1)^3 by
    rw [card_word]
    generalize 2^a = b
    ring_nf
    gcongr <;> omega) using 1
  funext x j
  apply Bool.eq_iff_iff.mpr
  rw [hits,decide_eq_true_eq,decide_eq_true_eq,(totals_eq (Fintype.card_fin _) _ _).1]
  change _ ↔ 0 < _
  rw [card_pos]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨Fin.castLE hn i,?_⟩
    simp [matched,addresses,i.isLt,hi]
  · rintro ⟨i,hi⟩
    by_cases h : i.val < n
    · exact ⟨⟨_,h⟩,by simpa [matched,addresses,h] using hi⟩
    · simp [matched,addresses,h] at hi

variable (e : Inputs I r ≃ Word a)

def marks (x : Fin n → Word a) (u : I) := decide (∃ i, (e.symm (x i)).1 = u)

theorem marks_limit (x : Fin n → Word a) : (supp (marks e x)).card ≤ n := by
  have he : supp (marks e x) ⊆ univ.image (fun i => (e.symm (x i)).1) := by
    intro i hi
    simpa [marks] using hi
  exact (card_le_card he).trans (card_image_le.trans (by simp))

omit [Fintype I] in
theorem marks_hit (x : Fin n → Word a) (i : Fin n) : marks e x (e.symm (x i)).1 = true :=
  decide_eq_true ⟨i,rfl⟩

theorem marks_cost (hn : n ≤ 2^a) :
    Computes (marks (n:=n) e) (25000*2^a*(a+1)^3 + Fintype.card I*lut (2*r)) := by
  let f (z : Word a → Bool) (u : I) := decide (∃ k, z (e (u,k)) = true)
  have hc (u : I) : Computes (fun z => f z u) (lut (2*r)) := by
    have hp : Projection (fun z : Word a → Bool => fun k => z (e (u,k))) :=
      fun i => .inr ⟨(e (u,i.1),i.2),fun _ => rfl⟩
    have h := (local_bit (fun y : Fin (2*r) → Bool => decide (∃ k, y k = true))).pre hp
    simpa only [width_array,Fintype.card_fin,width_bool,mul_one] using h
  convert (hits_cost hn).seq (Computes.assemble (f:=f) hc) using 1
  funext x u
  apply Bool.eq_iff_iff.mpr
  simp only [marks,f,hits,decide_eq_true_eq]
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨(e.symm (x i)).2,i,(e.apply_symm_apply _).symm⟩
  · rintro ⟨k,i,h⟩
    exact ⟨i,by rw [h,e.symm_apply_apply]⟩

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
