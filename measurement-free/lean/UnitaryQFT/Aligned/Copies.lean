import UnitaryQFT.Aligned.Route

/-! Replicating a data register commutes with changing the payload of each marked row. In particular, the input and output tests read the same slot on opposite sides of the Fourier circuit. -/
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


namespace Match

def edit (h : Word p → Bool) (g : Word p → Word p) (x : Data m p A) : Data m p A :=
  (fun i => x.1 i && h (x.2 i).1,fun i => (g (x.2 i).1,(x.2 i).2))

theorem change (v : Match f x y) (h : Word p → Bool) (g : Word p → Word p) :
    Match f (edit h g x) (edit h g y) := by
  constructor
  · funext i
    simp only [edit,←v.flags]
    cases hi : x.1 i
    · simp
    · rw [←v.payload i hi]
  · intro i hi
    have hh := (Bool.and_eq_true _ _).mp hi
    simp only [edit,←v.payload i hh.1]

theorem half (v : Match f x y) : Match f (downs x) (downs y) :=
  v.change (fun t => decide (2 ≤ t.val)) pairs

theorem odd (v : Match f x y) : Match f (oddRows x) (oddRows y) :=
  v.change (fun t => bit t 0) (fun t => twice (pairs t) false)

theorem twice_row (v : Match f x y) (b : Bool) : Match f (duplicate b x) (duplicate b y) := by
  refine ⟨v.flags,fun i hi => ?_⟩
  simp only [duplicate,←v.payload i hi]

theorem link {z : Data n p A} {w : Data n p B} (v : Match f x y) (u : Match f z w) :
    Match f (Replicate.append x z) (Replicate.append y w) := by
  constructor
  · simp only [Replicate.append,v.flags,u.flags]
  · intro i hi
    simp only [Replicate.append] at hi ⊢
    revert hi
    cases finSumFinEquiv.symm i with
    | inl j => exact v.payload j
    | inr j => exact u.payload j

end Match

theorem compatible [Reg A] [Reg B] (c : Machine) (l : Codec A a) (v : Codec B b)
    (h : Match f x y) (ht : total x ≤ 2^k) :
    Match f (produce c l p k x) (produce c v p k y) := by
  induction k generalizing m with
  | zero =>
    simp only [Replicate.produce]
    exact shrink c l v h.odd ((Copies.card (leaf ht)).trans_le ht)
  | succ k ih =>
    let sub := compact c l (2^k) (downs x)
    have hsub : Copies (downs x) (produce c l p k sub) := by
      intro T _ g
      rw [Replicate.correct c l k sub (sub_count c l ht) g]
      exact ordered_compress _ _ _ (enough ht) g
    simp only [Replicate.produce]
    have hs := ih (shrink c l v h.half (enough ht)) (sub_count c l ht)
    apply shrink c l v (h.odd.link ((hs.twice_row false).link (hs.twice_row true)))
    exact (Copies.card (combine_copies hsub)).trans_le ht

end Aligned

end UnitaryQFT.Preprocessing.Wired
