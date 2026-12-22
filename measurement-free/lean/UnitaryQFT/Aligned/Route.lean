import UnitaryQFT.Replicate.Generate

/-! Two executions with the same marked rows use the same positions. We identify the destination of a row by sending back a bit supported only at that destination. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Aligned

open BitPlans BitPlans.Code Compact Replicate
variable {g p l k m n d s r a b i j K H q w J : ℕ} {A B D I : Type}
  {x : Data m p A} {y : Data m p B} {f : A → B}


structure Match (f : A → B) (x : Data m p A) (y : Data m p B) : Prop where
  flags : x.1 = y.1
  payload : ∀ i, x.1 i = true → ((x.2 i).1, f (x.2 i).2) = y.2 i

theorem same_flags {u v : Marks m} {z : Marks n} {r : Marks n}
    (e : Active u ≃ Active z) (t : Active v ≃ Active r) (h : u = v)
    (hpos : ∀ (i : Active u) (j : Active v), i.val = j.val → (e i).val = (t j).val) :
    z = r := by
  subst v
  funext k
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hk
    obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
    have hh := hpos i i rfl
    rw [hi] at hh
    exact (show k = _ from hh).symm ▸ (t i).property
  · intro hk
    obtain ⟨i,hi⟩ := t.surjective ⟨k,hk⟩
    have hh := hpos i i rfl
    rw [hi] at hh
    exact (show _ = k from hh) ▸ (e i).property

variable [Reg A] [Reg B] (c : Machine) (l : Codec A a) (v : Codec B b)

theorem shrink (h : Match f x y) (hs : (support x.1).card ≤ n) :
    Match f (compact c l n x) (compact c v n y) := by
  obtain ⟨e,he⟩ := delivered c ((Codec.plain p).prod l) (Codec.plain 1) n x hs
  obtain ⟨t,ht⟩ := delivered c ((Codec.plain p).prod v) (Codec.plain 1) n y (h.flags ▸ hs)
  have heq (i : Active x.1) (j : Active y.1) (hij : i.val = j.val) :
      (e i).val = (t j).val := by
    let r := fun k : Fin (c.size n) => if k = (e i).val then (1:Word 1) else 0
    have hk : r (e i).val = r (t j).val := by
      rw [←(he i).2 r,←(ht j).2 r,answers,answers,hij]
      exact congrArg (fun w : Marks m => (Codec.plain 1).dec
        (c.expand m n (w,fun j => (Codec.plain 1).enc (r j)) j.val)) h.flags
    by_contra hn
    simp only [r,if_pos rfl,if_neg (Ne.symm hn)] at hk
    exact (by decide : (1:Word 1) ≠ 0) hk
  refine ⟨same_flags e t h.flags heq,fun k hk => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨k,hk⟩
  let j : Active y.1 := ⟨i.val,by rw [←h.flags]; exact i.property⟩
  have h₁ : (e i).val = k := congrArg Subtype.val hi
  have h₂ : (t j).val = k := (heq i j rfl).symm.trans h₁
  have ha := (he i).1
  have hb := (ht j).1
  rw [h₁] at ha
  rw [h₂] at hb
  unfold compact
  rw [ha,hb]
  exact h.payload i.val i.property

end Aligned

end UnitaryQFT.Preprocessing.Wired
