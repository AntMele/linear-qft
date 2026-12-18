import LinearQFT.Expanders.Moves

/-! Two disjoint images of each low nonzero frequency. -/

noncomputable section
namespace LinearQFT.Expanders
open Matrix Finset

variable {p : ℕ}

def size (x : Word p) := x.valMinAbs.natAbs

def low (p : ℕ) : Finset (Point p) :=
  univ.filter (fun w => w ≠ 0 ∧ tiny w.1 ∧ tiny w.2)

def slope (w : Point p) := decide (size w.1 < size w.2)

def leave (w : Point p) (b : Bool) : Point p :=
  step p (.shear (slope w) b) w

def classify (x y : Word p) := decide (5 * size x ≤ size y)

theorem rise_size (x y : Word p) (b : Bool) (hx : tiny x) (hxy : size y ≤ size x)
    (hp : 0 < size x) :
    size x < size (rise x y b) ∧ classify x (rise x y b) = b := by
  have he : (rise x y b).valMinAbs = y.valMinAbs + (amount b : ℤ)*x.valMinAbs := by
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨?_,?_⟩
    · simp [rise]
    · unfold tiny at hx
      unfold size at hxy hp
      change -((2^p:ℕ):ℤ) < _ ∧ _ ≤ ((2^p:ℕ):ℤ)
      cases b <;> simp only [amount, Bool.false_eq_true,↓reduceIte,Nat.cast_ofNat] <;> omega
  unfold classify size at *
  rw [he]
  cases b <;> norm_num [amount] <;> omega

theorem recover (z : Point p) (hz : z ∈ low p) (b : Bool) :
    slope (leave z b) = !(slope z) ∧
    (if slope z then classify (leave z b).2 (leave z b).1
     else classify (leave z b).1 (leave z b).2) = b := by
  obtain ⟨hne,hx,hy⟩ := (mem_filter.mp hz).2
  have hn : size z.1 ≠ 0 ∨ size z.2 ≠ 0 := by
    by_contra! h
    simp [size,ZMod.valMinAbs_eq_zero] at h
    exact hne (Prod.ext h.1 h.2)
  unfold leave
  cases h : slope z with
  | false =>
    have hl : size z.2 ≤ size z.1 := by simpa [slope] using h
    obtain ⟨hh,hb⟩ := rise_size z.1 z.2 b hx hl (by omega)
    exact ⟨decide_eq_true hh,hb⟩
  | true =>
    have hl : size z.1 < size z.2 := by simpa [slope] using h
    obtain ⟨hh,hb⟩ := rise_size z.2 z.1 b hy hl.le (by omega)
    exact ⟨decide_eq_false hh.not_gt,hb⟩

theorem disjoint_images :
    Set.InjOn (fun z : Point p × Bool => leave z.1 z.2) (↑(low p ×ˢ (univ : Finset Bool)) : Set (Point p × Bool)) := by
  rintro ⟨x,b⟩ hx ⟨y,c⟩ hy he
  change leave x b = leave y c at he
  obtain ⟨h₁,h₂⟩ := recover x (mem_product.mp hx).1 b
  obtain ⟨h₃,h₄⟩ := recover y (mem_product.mp hy).1 c
  rw [he] at h₁ h₂
  have h : slope x = slope y := by simpa using congrArg Bool.not (h₁.symm.trans h₃)
  rw [h] at h₂
  have hb : b = c := h₂.symm.trans h₄
  subst c
  unfold leave at he
  rw [h] at he
  exact Prod.ext ((step p _).injective he) rfl

end LinearQFT.Expanders
