import UnitaryQFT.Product.Levels

/-! Flatten the recursive test and bound the size of its first Fourier
support. The same order of the words is used in the test and the cut. -/
noncomputable section
namespace UnitaryQFT.Product.Cyclic
open Finset Matrix
open scoped Classical
variable {M p D n a j t u v k g h d : ℕ} [NeZero p] {C : Type} [Fintype C] [DecidableEq C]

def positions (n : ℕ) (C : Type) [Fintype C] := 4*n*Fintype.card C
def columns (n : ℕ) (C : Type) [Fintype C] := 3*n*Fintype.card C

def enumeration (n : ℕ) (C : Type) [Fintype C] :
    Fin (positions n C) ≃ Slice n C :=
  Fintype.equivOfCardEq (by simp [positions,Slice,mul_assoc])

def numbering (n : ℕ) (C : Type) [Fintype C] :
    Fin (columns n C) ≃ Seed n C :=
  Fintype.equivOfCardEq (by simp [columns,Seed,mul_assoc])

def flat (M a j : ℕ) (G : ∀ i : ℕ, Net p (2^k) (Fin i) C) :=
  (tree M a G j).renumber (enumeration _ _) (numbering _ _)

def support (M p D n t : ℕ) [NeZero M] [NeZero p] (C : Type) [Fintype C] :=
  univ.filter (fun x : Grid M (Fin (positions n C)) =>
    four p D (x ∘ (enumeration n C).symm) ≤ t)

def unpack (n : ℕ) (C : Type) [Fintype C] (x : Grid M (Fin (positions n C))) :
    Grid M ((Fin 4 × Fin n) × C) := fun z => x ((enumeration n C).symm (z.1.1,z.1.2,z.2))

theorem unpack_inj (n : ℕ) (C : Type) [Fintype C] :
    Function.Injective (unpack (M := M) n C) := by
  intro x y he
  funext i
  let z := enumeration n C i
  have hh := congrFun he ((z.1,z.2.1),z.2.2)
  simpa only [unpack,z,Prod.mk.eta,Equiv.symm_apply_apply] using hh

omit [DecidableEq C] in
theorem support_size [NeZero M] (hp : M+1 = 2^p) (hD : 4 ≤ D) (hh : 0 < h)
    (hd : 4*n*p*(Fintype.card C * 2) ≤ d*h) :
    (support M p D n t C).card ≤ 2^(d+h*(t*(Fintype.card C * 2))) := by
  rw [← card_image_of_injective _ (unpack_inj n C)]
  apply frequency_count hp hD hh (by simpa)
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have he := (mem_filter.mp hz).2
  rw [four_cost] at he
  rw [weight_cost]
  exact he

theorem flat_kills [NeZero M] (hp : M+1 = 2^p) (hk : 1048576 ≤ k) (hb : k^12 ≤ 2^k)
    (hg : g ≤ k^2) (hc : Fintype.card C = (2*k)^10)
    (G : ∀ n : ℕ, Net p (2^k) (Fin n) C) (ha : 0 < a) (hm : localTests M a g G)
    (ht : t < 4^j) (hs : density k g * t ≤ span a j * p) :
    (flat M a j G).kills (fun x y =>
       four p (threshold k) (x ∘ (enumeration (span a j) C).symm) +
       four p (threshold k) (y ∘ (enumeration (span a j) C).symm)) t :=
  Check.renumber_kills _ _ _ (tree_kills hp hk hb hg hc G ha hm ht hs)

omit [DecidableEq C] in
theorem support_weight [NeZero M] (x : Grid M (Fin (positions n C)))
    (hx : x ∈ support M p D n u C) (y : Grid M (Fin (positions n C)))
    (hy : y ∈ support M p D n v C) :
    four p D (x ∘ (enumeration n C).symm) + four p D (y ∘ (enumeration n C).symm) ≤ u+v :=
  Nat.add_le_add (mem_filter.mp hx).2 (mem_filter.mp hy).2

end UnitaryQFT.Product.Cyclic
