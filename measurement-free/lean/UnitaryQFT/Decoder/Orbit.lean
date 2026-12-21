import UnitaryQFT.Decoder.OrbitBits

/-! Appendix F. Every free address action yields all the bucket
partitions. A single coordinate system per orbit makes the conversion
between the child and parent locators affine. -/

noncomputable section
namespace UnitaryQFT.Voting
open Finset
namespace Orbit

variable {I : Type} [DecidableEq I] {t : ℕ} {a : Color → I → AddressBits t → I}
  {p : Color → I → AddressBits t}

def partition (h : Free a) (hp : ∀ c i x, p c (a c i x) = p c i + x) : Partitions I where
  bucket := fiber a
  mem := h.self
  same := h.same
  size := fun u c i => (h.size_all u c i).le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (min_le_left u t)))
  addr := fun u c i => low t u (p c i)
  unique := by
    intro u c i j hj he
    obtain ⟨x,rfl⟩ := mem_fiber.mp hj
    rw [hp,map_add] at he
    have hh : low t u (low u t x) = 0 := add_left_cancel (he.symm.trans (add_zero _).symm)
    rw [low_cancel hh,h.zero]

variable (h : Free a)

def center (u : ℕ) (c : Color) (i : I) := rep (fiber a u c i) ⟨i,h.self u c i⟩

theorem center_mem (u : ℕ) (c : Color) (i : I) : center h u c i ∈ fiber a u c i :=
  rep_mem _ _

theorem center_eq (u : ℕ) (c : Color) (i : I) :
    fiber a u c (center h u c i) = fiber a u c i := h.same _ _ _ _ (center_mem _ _ _ _)

def children (u : ℕ) (c : Color) (i : I) : Finset I :=
  (fiber a (u+2) c i).image (center h (u+1) c)

theorem cover (u : ℕ) (c : Color) (i : I) :
    (children h u c i).biUnion (fiber a (u+1) c) = fiber a (u+2) c i := by
  ext z
  rw [mem_biUnion]
  constructor
  · rintro ⟨j,hj,hz⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    rw [center_eq] at hz
    rw [← h.same _ _ _ y hy]
    exact nested a (Nat.le_succ _) c y hz
  · intro hz
    refine ⟨center h (u+1) c z,mem_image.mpr ⟨z,hz,rfl⟩,?_⟩
    rw [center_eq]
    exact h.self _ _ _

theorem disjoint (u : ℕ) (c : Color) (i : I) :
    Set.PairwiseDisjoint (↑(children h u c i) : Set I) (fiber a (u+1) c) := by
  intro l hl r hr hne
  obtain ⟨x,_,rfl⟩ := mem_image.mp hl
  obtain ⟨y,_,rfl⟩ := mem_image.mp hr
  apply disjoint_left.mpr
  intro z hz hw
  rw [center_eq] at hz hw
  apply hne
  unfold center
  congr 1
  exact (h.same _ _ _ _ hz).symm.trans (h.same _ _ _ _ hw)

def refineBuckets (hp : ∀ c i x, p c (a c i x) = p c i + x) :
    Partitions.Refinement (partition h hp) where
  children := children h
  cover := cover h
  disjoint := disjoint h
  lift := fun u c _ j => Partitions.extend (low (u+1) (u+2))
    (low t (u+2) (p c j) - low (u+1) (u+2) (low t (u+1) (p c j)))
  local_addr := by
    intro u c i j _ z hz
    obtain ⟨x,rfl⟩ := mem_fiber.mp hz
    rw [Partitions.extend_addr]
    apply Prod.ext
    · rfl
    · change low (u+1) (u+2) (low t (u+1) (p c (a c j (low (u+1) t x)))) +
        (low t (u+2) (p c j) - low (u+1) (u+2) (low t (u+1) (p c j))) =
        low t (u+2) (p c (a c j (low (u+1) t x)))
      rw [hp,map_add,map_add,map_add,low_supported]
      abel

end Orbit

variable {I : Type} [Fintype I] [DecidableEq I] {t : ℕ}

omit [Fintype I] in
theorem orbit_partitions (a : Color → I → AddressBits t → I)
    (h0 : ∀ c i, a c i 0 = i)
    (ha : ∀ c i x y, a c (a c i x) y = a c i (x+y))
    (hf : ∀ c i x, a c i x = i → x = 0) :
    ∃ P : Partitions I, Nonempty (Partitions.Refinement P) ∧
      (∀ u c i j, P.Step u c i j → ∃ x : AddressBits t,
        (∀ l : Fin (8*t), 8*u ≤ l.val → x l = 0) ∧ a c i x = j) ∧
      ∀ u ≤ t, ∀ c i, (P.bucket u c i).card = 2^(8*u) := by
  have h : Orbit.Free a := ⟨h0,ha,hf⟩
  obtain ⟨p,hp⟩ := h.coordinates
  refine ⟨Orbit.partition h hp,⟨Orbit.refineBuckets h hp⟩,?_,fun _ hu c i => h.size hu c i⟩
  intro u c i j hj
  obtain ⟨y,hy⟩ := Orbit.mem_fiber.mp hj.1
  refine ⟨Orbit.low u t y,fun l hl => ?_,hy⟩
  exact dif_neg (not_lt.mpr hl)

end UnitaryQFT.Voting
