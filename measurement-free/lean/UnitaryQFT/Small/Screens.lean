import UnitaryQFT.Small.Chunk

/-! The same predicate is used on every subword. Only the subword containing an address checks the corresponding bit. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Small

open Product.Cyclic.Fixed Product.Cyclic.Fixed.Tiny Series Inner Voting.Sort
open scoped Real
variable {w h n t m s d a b K : ℕ}

local notation "D" => (14+2*t)
local notation "K₀" => (2^m)
set_option maxHeartbeats 1300000


abbrev Flags (K : ℕ) := (Fin K → Bool) × (Fin K → Bool) × (Fin K → Bool)
abbrev Bundle (w t m : ℕ) := (Query w t m × Bounds (14+2*t)) × Flags (2^m)

def lefts (q : Query w t m) (i : Fin K₀) := (q.2.1 i).1
def rights (q : Query w t m) (i : Fin K₀) := (q.2.1 i).2

theorem lefts_proj : Projection (lefts (w:=w) (t:=t) (m:=m)) :=
  fun p => .inr ⟨.inr (.inl (p.1,.inl p.2)),fun _ => rfl⟩
theorem rights_proj : Projection (rights (w:=w) (t:=t) (m:=m)) :=
  fun p => .inr ⟨.inr (.inl (p.1,.inr p.2)),fun _ => rfl⟩

def bundle (v : Slice w h t m) : Bundle w t m :=
  (v.1,peek v.2.1.1 (lefts v.1.1),peek v.2.1.2 (rights v.1.1),peek v.2.2.1 v.1.1.2.2.1)

structure Room (h m C : ℕ) : Prop where
  power : ∃ a : ℕ, h = 2^a
  two : 2 ≤ h
  reads : ∀ {s : ℕ}, 2 ≤ s → Computes (readAt (s:=s) (q:=paperWidth s)) (C*s)
  words : 2^m ≤ degree h (paperWidth h)
  digits : 2^m ≤ degree (128*h) (paperWidth (128*h))

theorem bundle_cost {C : ℕ} (u : Room h m C) :
    Computes (bundle (w:=w) (t:=t) (h:=h) (m:=m)) (130*(C*h)) := by
  have hp : Projection (fun v : Slice w h t m => v.1.1) := Projection.fst.comp Projection.fst
  have hx : Projection (fun v : Slice w h t m => v.2.1) := Projection.fst.comp Projection.snd
  have hx' := peek_cost u.power u.words (u.reads u.two) (Projection.fst.comp hx)
    (lefts_proj.comp hp)
  have hy' := peek_cost u.power u.words (u.reads u.two) (Projection.snd.comp hx)
    (rights_proj.comp hp)
  have ht : ∃ a, 128*h = 2^a := by
    obtain ⟨a,ha⟩ := u.power
    exact ⟨7+a,by rw [pow_add,ha]; norm_num⟩
  have hz : Projection (fun v : Slice w h t m => v.2.2.1) :=
    Projection.fst.comp (Projection.snd.comp Projection.snd)
  have hh := peek_cost ht u.digits (u.reads (by have := u.two;omega)) hz
    (Projection.fst.comp (Projection.snd.comp (Projection.snd.comp hp)))
  exact ((Computes.proj Projection.fst).pair (hx'.pair (hy'.pair hh))).mono (by ring_nf;omega)

def screen (v : Bundle w t m) (i : Fin K₀) : Prop :=
  i.val < v.1.1.1.val+1 →
    (inside v.1.2.1 (lefts v.1.1 i) →
      (rights v.1.1 i).val < v.1.2.2.2.1.val ∧ v.2.1 i = true) ∧
    (inside v.1.2.1 (rights v.1.1 i) → v.2.2.1 i = true) ∧
    (inside v.1.2.2.1 (v.1.1.2.2.1 i) → v.2.2.2 i = true) ∧
    reciprocalBit (i.val+1) (v.1.1.2.2.2 i).val = true

instance (v : Bundle w t m) (i : Fin K₀) : Decidable (screen v i) := by
  unfold screen
  infer_instance

theorem implies {X : Type} [Reg X] {f g : X → Bool} (hf : Computes f a) (hg : Computes g b) :
    Computes (fun x => !(f x && !g x)) (a+b+61) :=
  (hf.conjunction hg.negate).negate.mono (by omega)

theorem screen_cost (hm : m ≤ t) (hd : logSize w = t+1) (i : Fin K₀) :
    Computes (fun v : Bundle w t m => decide (screen v i)) (50000*(t+8)^3) := by
  have q : Projection (fun v : Bundle w t m => v.1.1) := Projection.fst.comp Projection.fst
  have r : Projection (fun v : Bundle w t m => v.1.2) := Projection.snd.comp Projection.fst
  have u : Projection (fun v : Bundle w t m => v.2) := Projection.snd
  have h₁ := (get_proj i).comp (lefts_proj.comp q)
  have h₂ := (get_proj i).comp (rights_proj.comp q)
  have hdg := Projection.snd.comp (Projection.snd.comp q)
  have h₃ := (get_proj i).comp (Projection.fst.comp hdg)
  have h₄ := (get_proj i).comp (Projection.snd.comp hdg)
  have ha := inside_cost h₁ (Projection.fst.comp r) (by omega)
  have hb := inside_cost h₂ (Projection.fst.comp r) (by omega)
  have hc := inside_cost h₃ (Projection.fst.comp (Projection.snd.comp r)) (by omega)
  have he := below_cost h₂ (Projection.fst.comp (Projection.snd.comp (Projection.snd.comp r)))
    (d:=D) (by omega) le_rfl
  have hx := implies ha (he.conjunction (.proj ((get_proj i).comp (Projection.fst.comp u))))
  have hy := implies hb (.proj ((get_proj i).comp (Projection.fst.comp (Projection.snd.comp u))))
  have hz := implies hc (.proj ((get_proj i).comp (Projection.snd.comp (Projection.snd.comp u))))
  have hi := (reciprocalBit_cost (n:=t) (by omega : 0 < i.val+1)
    (i.isLt.trans_le (Nat.pow_le_pow_right (by decide) hm))).pre h₄
  have hk := (ExactWord.field (Projection.fst.comp q) hm).test i.val
  have hr := implies hk (hx.conjunction (hy.conjunction (hz.conjunction hi)))
  convert hr.mono (show _ ≤ 50000*(t+8)^3 by rw [hd];ring_nf;omega) using 1
  funext v
  apply Bool.eq_iff_iff.mpr
  simp [screen, Nat.lt_succ_iff]

end Small

end UnitaryQFT.Preprocessing.Wired
