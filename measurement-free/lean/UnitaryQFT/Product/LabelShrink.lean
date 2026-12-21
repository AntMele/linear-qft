import UnitaryQFT.Product.LabelMarks
import UnitaryQFT.Product.LabelLookup
import UnitaryQFT.Product.Rayleigh

/-! Halve a lookup table and replace every key by its new address.
The large payloads only move through a bounded number of switches.
The sorting networks carry short addresses and counts. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
open LinearQFT LinearQFT.Circuit Encoding Finset Voting.Sort

variable {I A : Type} [Fintype I] [DecidableEq I] [Reg A] {n a d r : ℕ}
  [NeZero d] [NeZero r]

def price (d r : ℕ) := 50000 + lut (2*r) + planPrice d + forwardPrice d + backwardPrice d r

def Halves (n a : ℕ) (A : Type) [Reg A] (C : ℕ) : Prop :=
  ∃ F : Query (Fin n) A (a+1) → Query (Fin n) A a,
    Computes F (C*2^(a+1)*((a+2)^3+width A)) ∧ ∀ x, (F x).2 ∘ (F x).1 = x.2 ∘ x.1

omit [NeZero d] [NeZero r] in
private theorem prices (d r u a w : ℕ) (hu : u ≤ 2^(a+1)) :
    (25000*2^(a+1)*(a+1+1)^3 + u*lut (2*r) + u*((a+1)*planPrice d)) +
      (2^(a+1)*(a*forwardPrice d) + 2^a*(w*backwardPrice d r)) +
      10000*2^(a+1)*(a+1+1)^2*(a+1+1+a) ≤ price d r*2^(a+1)*((a+2)^3+w) := by
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ a+1 by omega)
  apply le_trans (b:=
    (25000*2^(a+1)*(a+1+1)^3 + 2^(a+1)*lut (2*r) + 2^(a+1)*((a+1)*planPrice d)) +
      (2^(a+1)*(a*forwardPrice d) + 2^(a+1)*(w*backwardPrice d r)) +
      10000*2^(a+1)*(a+1+1)^2*(a+1+1+a))
  · gcongr
  unfold price
  generalize 2^(a+1) = N
  generalize lut (2*r) = X
  generalize planPrice d = Y
  generalize forwardPrice d = Z
  generalize backwardPrice d r = W
  have hh : a+2 ≤ (a+2)^3+w := (Nat.le_self_pow (by decide : 3 ≠ 0) _).trans (by omega)
  have he : N*X ≤ X*N*((a+2)^3+w) := by
    rw [mul_comm N X]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hf : N*((a+1)*Y) ≤ Y*N*((a+2)^3+w) := by
    rw [mul_comm _ Y,← mul_assoc,mul_comm N]
    exact Nat.mul_le_mul_left _ (by omega)
  have hg : N*(a*Z) ≤ Z*N*((a+2)^3+w) := by
    rw [mul_comm _ Z,← mul_assoc,mul_comm N]
    exact Nat.mul_le_mul_left _ (by omega)
  have hk : N*(w*W) ≤ W*N*((a+2)^3+w) := by
    rw [mul_comm _ W,← mul_assoc,mul_comm N]
    exact Nat.mul_le_mul_left _ (by omega)
  have hm : 10000*N*(a+1+1)^2*(a+1+1+a) ≤ 20000*N*(a+2)^3 := calc
    _ ≤ 10000*N*(a+1+1)^2*(2*(a+2)) := by gcongr;omega
    _ = _ := by ring
  linarith only [he,hf,hg,hk,hm,show 0 ≤ N*w by omega, show 0 ≤ N*(a+2)^3 by omega]

theorem halve [Nonempty I] (σ : Fin d → Equiv.Perm I) (hg : Base.Good σ)
    (hd : d = 8*r) (hr : 2048 ≤ r) (e : Inputs I r ≃ Word (a+1)) (l : Outputs I r ≃ Word a)
    (hn : 16*n ≤ Fintype.card I) : Halves n a A (price d r) := by
  let X := Query (Fin n) A (a+1)
  have he : Fintype.card (Inputs I r) = 2^(a+1) := (Fintype.card_congr e).trans (card_word _)
  have hl : Fintype.card (Outputs I r) = 2^a := (Fintype.card_congr l).trans (card_word _)
  have hu : Fintype.card I ≤ 2^(a+1) := by
    rw [← he]; simp only [Inputs,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hpos : 0 < 2^(a+1) := by positivity
  have hh : n ≤ 2^(a+1) := by omega
  have hm := ((marks_cost e hh).seq (plan_cost σ r (a+1))).pre
    (show Projection (fun x : X => x.1) from Projection.fst)
  let Y := X × (I → Mask d)
  have h₀ := (Computes.proj (Projection.self X)).pair hm
  have h₁ := ((dest_cost σ l).pre (show Projection (fun y : Y => y.2) from Projection.snd)).map
    (show Projection (fun z : Inputs I r → Word a => z ∘ e.symm) from
      fun i => .inr ⟨(e.symm i.1,i.2),fun _ => rfl⟩)
  have hy : Projection (fun y : Y => y.1.2 ∘ e) :=
    fun i => .inr ⟨.inl (.inr (e i.1,i.2)),fun _ => rfl⟩
  have h₂ := ((source_cost (r:=r) σ A).pre (projPair Projection.snd hy)).map
    (show Projection (fun z : Outputs I r → A => z ∘ l.symm) from
      fun i => .inr ⟨(l.symm i.1,i.2),fun _ => rfl⟩)
  have hk := Computes.proj
    (show Projection (fun y : Y => y.1.1) from Projection.fst.comp Projection.fst)
  have h₃ := (hk.pair h₁).pair h₂
  have h₄ := ((Lookup.lookup (Word a) hh).pre Projection.fst).pair
    (Computes.proj (Projection.snd (B:=Word a → A)))
  have h := (h₀.seq h₃).seq h₄
  rw [he,hl,width_word,zero_add,zero_add,add_zero] at h
  refine ⟨_,h.mono (prices d r _ a (width A) hu),fun x => ?_⟩
  funext i
  let z := marks e x.1
  let u := e.symm (x.1 i)
  have hz : (supp z).card ≤ n := marks_limit e _
  have hs : 2*r ≤ (supp (plan σ r (a+1) z u.1)).card :=
    enough σ hg hd hr _ _ (by omega) (by omega) _ (marks_hit e _ i)
  change x.2 (e (source σ (plan σ r (a+1) z)
    (l.symm (l (dest σ (plan σ r (a+1) z) u))))) = x.2 (x.1 i)
  rw [l.symm_apply_apply,return_slot σ _ _ _ hs]
  exact congrArg x.2 (e.apply_symm_apply _)

theorem half_compactor :
    ∃ C : ℕ, ∀ {n a : ℕ} (A : Type) [Reg A], 25 ≤ a → 32768*n ≤ 2^a → Halves n a A C := by
  refine ⟨price 16384 2048,?_⟩
  intro n a A _ ha hn
  let m := 2^(a-25)*16384
  have he : 2^a = m*2048 := by
    dsimp [m]
    rw [mul_assoc,show 16384*2048 = 2^25 by decide,← pow_add,Nat.sub_add_cancel ha]
  have hm : 0 < m := by dsimp [m]; positivity
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨σ,hσ⟩ := Base.graph_family.matchings 16384 (by decide) (a-25)
  let e : Inputs (Fin m) 2048 ≃ Word (a+1) := Fintype.equivOfCardEq (by
    simp only [Inputs,Fintype.card_prod,Fintype.card_fin,card_word,pow_succ,he]
    ring)
  let l : Outputs (Fin m) 2048 ≃ Word a := Fintype.equivOfCardEq (by
    simp only [Outputs,Fintype.card_prod,Fintype.card_fin,card_word,he])
  apply halve σ hσ (by decide) le_rfl e l
  rw [Fintype.card_fin]
  omega

end UnitaryQFT.Product.Cyclic.Fixed.Tiny.Peel
