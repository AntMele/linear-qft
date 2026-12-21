import UnitaryQFT.Decoder.GridBits
import UnitaryQFT.Decoder.Orbit
import UnitaryQFT.Decoder.VoteLayer

/-! The two-color arrays in Appendix F. Each row or column occupies
a single bucket, with the varying address bits given by a fixed
injection. All positions, including padding positions, occur once. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open Finset Decoder Orbit
open scoped Classical
variable {u t : ℕ} {c d : Color} {α : Color → ColorField}

def shift (α : Color → ColorField) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (w : Lane u × Lane u) :=
  moveBy α c (moveBy α d i (extend hu h.symm w.1)) (extend hu h w.2)

theorem shift_zero (ha : Colors α) (hu : u ≤ t) (h : c ≠ d) (i : Position t) :
    shift α hu h i 0 = i := by
  simp only [shift,Prod.fst_zero,Prod.snd_zero,map_zero,(move_free ha).zero]

theorem shift_add (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (v w : Lane u × Lane u) :
    shift α hu h (shift α hu h i v) w = shift α hu h i (v+w) := by
  simp only [shift,Prod.fst_add,Prod.snd_add,map_add]
  rw [commute ha hu h,(move_free ha).add,(move_free ha).add]

theorem shift_free (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (v : Lane u × Lane u) (hv : shift α hu h i v = i) : v = 0 := by
  have he : moveBy α d i (extend hu h.symm v.1) = moveBy α c i (-extend hu h v.2) := by
    conv => rhs; rw [← hv]
    unfold shift
    rw [(move_free ha).add,add_neg_cancel,(move_free ha).zero]
  obtain ⟨hl,hr⟩ := transverse ha h.symm i he
  apply Prod.ext
  · exact injective hu h.symm (hl.trans (map_zero _).symm)
  · exact injective hu h ((neg_eq_zero.mp hr).trans (map_zero _).symm)

theorem shift_injective (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) : Function.Injective (shift α hu h i) := by
  intro v w he
  apply sub_eq_zero.mp
  apply shift_free ha hu h i
  rw [sub_eq_add_neg, ← shift_add ha,he,shift_add ha,add_neg_cancel,shift_zero ha]

private theorem split_orbits {I L : Type} [Fintype I] [DecidableEq I] [Fintype L]
    [AddCommGroup L] (a : I → L → I) (h0 : ∀ i, a i 0 = i)
    (ha : ∀ i v w, a (a i v) w = a i (v+w)) (hin : ∀ i, Function.Injective (a i)) :
    ∃ (B : Type) (_ : Fintype B) (r : B → I),
      Function.Bijective (fun z : B × L => a (r z.1) z.2) := by
  let G (i : I) := univ.image (a i)
  have he (i : I) : i ∈ G i := mem_image.mpr ⟨0,mem_univ _,h0 _⟩
  have hg (i : I) (v : L) : G (a i v) = G i := by
    ext j
    simp only [G,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨v+w,(ha i v w).symm⟩
    · rintro ⟨w,rfl⟩
      exact ⟨-v+w,by rw [ha,add_neg_cancel_left]⟩
  let B := ↥(univ.image G)
  have hb (b : B) : ∃ i, G i = b.val := by
    obtain ⟨i,_,hi⟩ := mem_image.mp b.property
    exact ⟨i,hi⟩
  choose r hr using hb
  refine ⟨B,inferInstance,r,?_,?_⟩
  · rintro ⟨b,v⟩ ⟨b',w⟩ huv
    change a (r b) v = a (r b') w at huv
    have hh := congrArg G huv
    rw [hg,hg,hr,hr] at hh
    have := Subtype.ext hh
    subst b'
    exact Prod.ext rfl (hin _ huv)
  · intro i
    let b : B := ⟨G i,mem_image_of_mem _ (mem_univ i)⟩
    have hi : i ∈ G (r b) := by rw [hr]; exact he _
    obtain ⟨w,_,hw⟩ := mem_image.mp hi
    exact ⟨(b,w),hw⟩

/-- At fixed scale and colors, an array is specified by its identifier,
row and column. The base address for a row may depend on the array and
row. The bits varying along the row are the same in all arrays. -/
structure Layout {I : Type} [Fintype I] [DecidableEq I] (P : Partitions I) (u : ℕ)
    {c d : Color} (h : c ≠ d) where
  Index : Type
  [finite : Fintype Index]
  entry : (Index × Lane u × Lane u) ≃ I
  row : ∀ l b a b' a', P.groupOf u c (entry (l,b,a)) =
    P.groupOf u c (entry (l,b',a')) ↔ b = b'
  column : ∀ l b a b' a', P.groupOf u d (entry (l,b,a)) =
    P.groupOf u d (entry (l,b',a')) ↔ a = a'
  left : ∀ l b a, P.addr u c (entry (l,b,a)) =
    P.addr u c (entry (l,b,0)) + putBits (slot h) a
  right : ∀ l b a, P.addr u d (entry (l,b,a)) =
    P.addr u d (entry (l,0,a)) + putBits (slot h.symm) b

attribute [instance] Layout.finite

private theorem fixed (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (b a : Lane u) :
    fiber (moveBy α) u c (shift α hu h i (b,a)) =
      fiber (moveBy α) u c (moveBy α d i (extend hu h.symm b)) := by
  apply (move_free ha).same
  exact mem_fiber.mpr ⟨putBits (slot h) a,rfl⟩

theorem row_iff (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (b a b' a' : Lane u) :
    fiber (moveBy α) u c (shift α hu h i (b,a)) =
    fiber (moveBy α) u c (shift α hu h i (b',a')) ↔ b = b' := by
  rw [fixed ha,fixed ha]
  refine ⟨fun he => ?_,fun hh => hh ▸ rfl⟩
  have hm := (move_free ha).self u c (moveBy α d i (extend hu h.symm b'))
  rw [← he] at hm
  obtain ⟨x,hx⟩ := mem_fiber.mp hm
  have hd : moveBy α d (moveBy α d i (extend hu h.symm b))
      (extend hu h.symm b' - extend hu h.symm b) = moveBy α d i (extend hu h.symm b') := by
    rw [(move_free ha).add,add_sub_cancel]
  exact (injective hu h.symm (sub_eq_zero.mp
    (transverse ha h _ (hx.trans hd.symm)).2)).symm

theorem swap (ha : Colors α) (hu : u ≤ t) (h : c ≠ d)
    (i : Position t) (b a : Lane u) :
    shift α hu h i (b,a) = shift α hu h.symm i (a,b) := commute ha hu h.symm i b a

section
variable [Fintype ColorField] (ha : Colors α) {p : Color → Position t → AddressBits t}
    (hp : ∀ c i x, p c (moveBy α c i x) = p c i + x)

omit [Fintype ColorField] in
theorem left_addr (hu : u ≤ t) (h : c ≠ d) (i : Position t) (b a : Lane u) :
    (partition (move_free ha) hp).addr u c (shift α hu h i (b,a)) =
    (partition (move_free ha) hp).addr u c (shift α hu h i (b,0)) +
      putBits (slot h) a := by
  simp only [partition,shift,hp,map_add,map_zero,add_zero,shrink_extend]

theorem layout (hu : u ≤ t) (h : c ≠ d) :
    Nonempty (Layout (partition (move_free ha) hp) u h) := by
  obtain ⟨B,fi,r,hr⟩ := split_orbits (shift α hu h) (shift_zero ha hu h)
    (shift_add ha hu h) (shift_injective ha hu h)
  refine ⟨⟨B,Equiv.ofBijective _ hr,?_,?_,?_,?_⟩⟩
  · intro l b a b' a'
    rw [Subtype.ext_iff]
    exact row_iff ha hu h (r l) b a b' a'
  · intro l b a b' a'
    rw [Subtype.ext_iff]
    change fiber _ u d (shift α hu h (r l) (b,a)) =
      fiber _ u d (shift α hu h (r l) (b',a')) ↔ _
    rw [swap ha,swap ha hu h]
    exact row_iff ha hu h.symm (r l) a b a' b'
  · intro l b a
    exact left_addr ha hp hu h (r l) b a
  · intro l b a
    have H := left_addr ha hp hu h.symm (r l) a b
    rw [swap ha,swap ha hu h.symm] at H
    exact H

/-- The same partition supports both the distinct-leaves proof and the
array layout for every ordered pair of colors and every scale. -/
theorem concrete (t : ℕ) :
    ∃ (P : Partitions (Position t)) (m : Mate (Position t)),
      Nonempty P.Refinement ∧ P.Separated m t ∧
      (∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u)) ∧
      (∀ u ≤ t, ∀ c d, ∀ h : c ≠ d, Nonempty (Layout P u h)) := by
  obtain ⟨α,hα⟩ := nine_colors
  have ha := move_free (t:=t) hα
  obtain ⟨p,hp⟩ := ha.coordinates
  let P := partition ha hp
  have hs : ∀ u c i j, P.Step u c i j → ∃ x : AddressBits t,
      (∀ l : Fin (8*t), 8*u ≤ l.val → x l = 0) ∧ moveBy α c i x = j := by
    intro u c i j hj
    obtain ⟨y,hy⟩ := mem_fiber.mp hj.1
    refine ⟨low u t y,fun l hl => ?_,hy⟩
    exact dif_neg (not_lt.mpr hl)
  obtain ⟨m,hm⟩ := separated_of_moves hα P hs
  exact ⟨P,m,⟨refineBuckets ha hp⟩,hm,fun u hu => ha.size hu,
    fun _ hu _ _ h => layout hα hp hu h⟩
end

namespace Layout
variable {I : Type} [Fintype I] [DecidableEq I] {P : Partitions I}
    {h : c ≠ d} (G : Layout P u h)

theorem cardinal :
    Fintype.card G.Index * (2^(8*(u/8)))^2 = Fintype.card I := by
  rw [← Fintype.card_congr G.entry,Fintype.card_prod,Fintype.card_prod,side,pow_two]

theorem headers :
    Fintype.card (G.Index × Lane u) * 2^(8*(u/8)) = Fintype.card I := by
  rw [Fintype.card_prod,side,mul_assoc,← pow_two,G.cardinal]

theorem header_bound :
    Fintype.card (G.Index × Lane u) * 2^(u-7) ≤ Fintype.card I := by
  rw [← G.headers]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

end Layout
end UnitaryQFT.Voting.Grid
