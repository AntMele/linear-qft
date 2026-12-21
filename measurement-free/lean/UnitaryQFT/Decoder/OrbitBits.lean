import UnitaryQFT.Decoder.Model

/-! Address coordinates for the bucket partitions. A low address
is extended by zeros for an action on the full orbit. -/

noncomputable section
namespace UnitaryQFT.Voting.Orbit
open Finset
variable {I : Type} [DecidableEq I] {t u v : ℕ}

def low (u v : ℕ) : AddressBits u →+ AddressBits v where
  toFun x l := if h : l.val < 8*u then x ⟨l.val,h⟩ else 0
  map_zero' := by funext l; simp
  map_add' x y := by funext l; simp; split <;> simp

theorem low_bit (x : AddressBits u) (l : Fin (8*v)) :
    low u v x l = if h : l.val < 8*u then x ⟨l.val,h⟩ else 0 := rfl

theorem low_back (hu : u ≤ t) (x : AddressBits u) : low t u (low u t x) = x := by
  funext l
  simp [low_bit,l.isLt,show l.val < 8*t by omega]

theorem low_up (hu : u ≤ v) (x : AddressBits u) :
    low v t (low u v x) = low u t x := by
  funext l
  by_cases h : l.val < 8*v
  · simp [low_bit,h]
  · simp [low_bit,h,show ¬ l.val < 8*u by omega]

theorem low_supported (x : AddressBits u) :
    low u v (low t u (low u t x)) = low t v (low u t x) := by
  funext l
  by_cases h : l.val < 8*u <;> simp [low_bit,h]

theorem low_cancel {x : AddressBits u} (h : low t u (low u t x) = 0) : low u t x = 0 := by
  funext l
  by_cases hl : l.val < 8*u
  · have hx := congrFun h ⟨l.val,hl⟩
    simpa [low_bit,hl,l.isLt] using hx
  · simp [low_bit,hl]

structure Free (a : Color → I → AddressBits t → I) : Prop where
  zero : ∀ c i, a c i 0 = i
  add : ∀ c i x y, a c (a c i x) y = a c i (x+y)
  free : ∀ c i x, a c i x = i → x = 0

variable {a : Color → I → AddressBits t → I}

omit [DecidableEq I] in
theorem Free.injective (h : Free a) (c : Color) (i : I) : Function.Injective (a c i) := by
  intro x y he
  apply sub_eq_zero.mp
  apply h.free c i
  rw [sub_eq_add_neg, ← h.add,he,h.add,add_neg_cancel,h.zero]

/-- Every translate of the lower-address subspace gives the same
bucket. This also applies at full width. -/
def fiber (a : Color → I → AddressBits t → I) (u : ℕ) (c : Color) (i : I) :=
  univ.image (fun x : AddressBits u => a c i (low u t x))

theorem mem_fiber {c : Color} {i j : I} :
    j ∈ fiber a u c i ↔ ∃ x : AddressBits u, a c i (low u t x) = j := by
  simp [fiber]

theorem Free.self (h : Free a) (u : ℕ) (c : Color) (i : I) : i ∈ fiber a u c i := by
  exact mem_fiber.mpr ⟨0,by rw [map_zero,h.zero]⟩

theorem Free.same (h : Free a) (u : ℕ) (c : Color) (i j : I)
    (hj : j ∈ fiber a u c i) : fiber a u c j = fiber a u c i := by
  obtain ⟨x,rfl⟩ := mem_fiber.mp hj
  ext z
  rw [mem_fiber,mem_fiber]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨x+y,by rw [map_add,h.add]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨-x+y,by rw [h.add,← map_add,add_neg_cancel_left]⟩

theorem nested (a : Color → I → AddressBits t → I) (hu : u ≤ v) (c : Color) (i : I) :
    fiber a u c i ⊆ fiber a v c i := by
  intro j hj
  obtain ⟨x,rfl⟩ := mem_fiber.mp hj
  exact mem_fiber.mpr ⟨low u v x,by rw [low_up hu]⟩

theorem Free.size (h : Free a) (hu : u ≤ t) (c : Color) (i : I) :
    (fiber a u c i).card = 2^(8*u) := by
  have he : Function.Injective (fun x : AddressBits u => a c i (low u t x)) := by
    intro x y hh
    simpa only [low_back hu] using congrArg (low t u) (h.injective c i hh)
  rw [fiber,card_image_of_injective _ he,card_univ]
  simp [AddressBits,ZMod.card]

theorem Free.size_all (h : Free a) (u : ℕ) (c : Color) (i : I) :
    (fiber a u c i).card = 2^(8*min u t) := by
  rcases le_total u t with hu|hu
  · rw [min_eq_left hu,h.size hu]
  · have he : fiber a u c i = fiber a t c i := by
      refine Subset.antisymm ?_ (nested a hu c i)
      intro j hj
      obtain ⟨x,rfl⟩ := mem_fiber.mp hj
      exact mem_fiber.mpr ⟨low u t x,by
        have hlow (y : AddressBits t) : low t t y = y := by funext l; simp [low_bit]
        rw [hlow]⟩
    rw [min_eq_right hu,he,h.size le_rfl]

/-- One representative is chosen for every full orbit. -/
def rep (S : Finset I) (hs : S.Nonempty) := Classical.choose hs

omit [DecidableEq I] in
theorem rep_mem (S : Finset I) (hs : S.Nonempty) : rep S hs ∈ S := Classical.choose_spec hs

theorem Free.coordinates (h : Free a) :
    ∃ p : Color → I → AddressBits t, ∀ c i x, p c (a c i x) = p c i + x := by
  let base (c : Color) (i : I) := rep (fiber a t c i) ⟨i,h.self t c i⟩
  have hb (c : Color) (i : I) : ∃ x, a c (base c i) x = i := by
    have hm : base c i ∈ fiber a t c i := rep_mem _ _
    have hi := h.self t c i
    rw [← h.same _ _ _ _ hm] at hi
    obtain ⟨x,hx⟩ := mem_fiber.mp hi
    exact ⟨low t t x,hx⟩
  choose p hp using hb
  refine ⟨p,fun c i x => h.injective c (base c i) ?_⟩
  have hm : a c i x ∈ fiber a t c i := by
    have hl : low t t x = x := by funext l; simp [low_bit]
    exact mem_fiber.mpr ⟨x,by rw [hl]⟩
  have he : base c (a c i x) = base c i := by
    unfold base
    congr 1
    exact h.same _ _ _ _ hm
  rw [← h.add,hp,← he,hp]

end UnitaryQFT.Voting.Orbit
