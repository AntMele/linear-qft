import UnitaryQFT.Events.Ranks

/-! Relabel the independently sampled physical slots by row, factor and rank. The relabeling preserves both the sum of the bit costs and the product of the amplitudes. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding
set_option synthInstance.maxSize 8192

namespace Events

open Compact Sampling Strips Digits Lottery Drawing
variable {A B D I : Type} {m n b a d i k p w g s t j h : ℕ}

variable {x : Boxes m s t} {y : Form m (s+t)} {v : Jobs n p s t} {a : Address m n}
variable (hk : s+t < p) (ha : Gather.Maps (send p x y) v a)
  (hv : Replicate.Copies (send p x y) v)

include hk ha hv in
theorem independent [Fintype D] [Nonempty D] (f : MatrixOf y D → ℂ) :
    avg (fun z : Fin n → D => f (fetch y a z)) = avg f := by
  let e := Equiv.ofBijective _ (place_bij hk ha hv)
  let t := (Equiv.arrowCongr e.symm (Equiv.refl D)).trans (Lottery.curry y D)
  let split := Equiv.piEquivPiSubtypeProd (fun i => v.1 i = true) (fun _ => D)
  rw [avg_equiv split (fun z => f (fetch y a z)) (fun z => f (t z.1)) (fun _ => rfl),avg_pairs]
  simp only [avg_constant]
  exact avg_equiv t _ _ (fun _ => rfl)

include hk ha in
theorem sent (z : Rank y) :
    (v.2 (rank a z)).2 = job x z.1 z.2.1 := by
  rw [rank,ha.read _ _ (by rw [send_size hk];exact z.2.2.isLt),send_read]

include hk ha hv in
theorem sum_rank {T : Type} [AddCommMonoid T] (f : Job s t → D → T) (z : Fin n → D) :
    (∑ i, if v.1 i then f (v.2 i).2 (z i) else 0) =
      ∑ i, ∑ j, ∑ l, f (job x i j) (fetch y a z i j l) := by
  have he : (∑ i, if v.1 i then f (v.2 i).2 (z i) else 0) =
      ∑ i : Compact.Active v.1, f (v.2 i.val).2 (z i.val) := by
    rw [←sum_filter]
    exact sum_subtype _ (fun i => by simp) _
  let e := Equiv.ofBijective _ (place_bij hk ha hv)
  rw [he,←e.sum_comp (fun i => f (v.2 i.val).2 (z i.val)), Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    congrArg (fun w => f w _) (sent hk ha ⟨i,j,l⟩)

include hk ha hv in
theorem prod_rank {T : Type} [CommMonoid T] (f : Job s t → D → T) (z : Fin n → D) :
    (∏ i, if v.1 i then f (v.2 i).2 (z i) else 1) =
      ∏ i, ∏ j, ∏ l, f (job x i j) (fetch y a z i j l) := by
  have he : (∏ i, if v.1 i then f (v.2 i).2 (z i) else 1) =
      ∏ i : Compact.Active v.1, f (v.2 i.val).2 (z i.val) := by
    rw [←prod_filter]
    exact prod_subtype _ (fun i => by simp) _
  let e := Equiv.ofBijective _ (place_bij hk ha hv)
  rw [he,←e.prod_comp (fun i => f (v.2 i.val).2 (z i.val)), Fintype.prod_sigma]
  refine prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_sigma]
  exact prod_congr rfl fun j _ => prod_congr rfl fun l _ =>
    congrArg (fun w => f w _) (sent hk ha ⟨i,j,l⟩)

end Events

end UnitaryQFT.Preprocessing.Wired
