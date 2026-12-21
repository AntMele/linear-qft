import UnitaryQFT.Decoder.Sort

/-! A network is a fixed list of comparator pairs. The permutation
maps an output position back to its original input position. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open Finset
variable {I : Type} [DecidableEq I] {n : ℕ}

abbrev Net (I : Type) := List (I × I)
def switch (c : I × I) (b : Bool) : Equiv.Perm I :=
  if b then Equiv.swap c.1 c.2 else Equiv.refl _
def flip (c : I × I) (x : I → ℕ) := decide (x c.2 < x c.1)

def perm : Net I → (I → ℕ) → Equiv.Perm I
  | [],_ => Equiv.refl _
  | c::cs,x =>
    let e := switch c (flip c x)
    (perm cs (x ∘ e)).trans e

def run (cs : Net I) (x : I → ℕ) := x ∘ perm cs x

theorem append (C D : Net I) (x : I → ℕ) :
    run (C ++ D) x = run D (run C x) := by
  induction C generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (x ∘ switch c (flip c x))

def Inside (e : Fin n → I) (cs : Net I) :=
  ∀ c ∈ cs, (∃ i, e i = c.1) ∧ (∃ j, e j = c.2)

variable {e : Fin n → I} {C : Net I}

theorem perm_outside (h : Inside e C) (x : I → ℕ) (i : I) (hi : ∀ j, e j ≠ i) :
    perm C x i = i := by
  induction C generalizing x with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h c (by simp)
    have hc : i ≠ c.1 := by rw [← ha];exact (hi _).symm
    have hd : i ≠ c.2 := by rw [← hb];exact (hi _).symm
    simp only [perm,Equiv.trans_apply,ih (fun c h' => h c (List.mem_cons_of_mem _ h'))]
    cases flip c x <;> simp [switch,Equiv.swap_apply_of_ne_of_ne hc hd]

theorem outside (h : Inside e C) (x : I → ℕ) (i : I) (hi : ∀ j, e j ≠ i) :
    run C x i = x i := congrArg x (perm_outside h x i hi)

theorem inside (h : Inside e C) (x : I → ℕ) (i : Fin n) :
    ∃ j, run C x (e i) = x (e j) := by
  let f := perm C x
  by_cases hh : ∃ j, e j = f (e i)
  · obtain ⟨j,hj⟩ := hh
    exact ⟨j,by rw [hj];rfl⟩
  exact (hh ⟨i,f.injective (perm_outside h x _ (not_exists.mp hh)).symm⟩).elim

omit [DecidableEq I] in
theorem apart {a : Fin (n+n) → I} (ha : Function.Injective a) (i j : Fin n) :
    a (L i) ≠ a (R j) := fun h => by
  have h' := congrArg Fin.val (ha h)
  simp only [L,R] at h'
  omega

theorem layer {a : Fin (n+n) → I} (ha : Function.Injective a) (s : Finset (Fin n)) :
    ∃ C : Net I, C.length = s.card ∧ Inside a C ∧
    ∀ x : I → ℕ, ∀ i : Fin n,
      let u := x (a (L i))
      let v := x (a (R i))
      run C x (a (L i)) = (if i ∈ s then min u v else u) ∧
      run C x (a (R i)) = (if i ∈ s then max u v else v) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],rfl,by simp [Inside],by simp [run,perm]⟩
  | @insert j s hj ih =>
    obtain ⟨C,hC,hI,hx⟩ := ih
    let c := (a (L j),a (R j))
    refine ⟨C ++ [c],by simp [hC,hj],?_,?_⟩
    · intro d hd
      simp only [List.mem_append,List.mem_singleton] at hd
      rcases hd with hd|rfl
      · exact hI d hd
      · exact ⟨⟨L j,rfl⟩,⟨R j,rfl⟩⟩
    · intro x i
      rw [append]
      have h := hx x j
      simp only [hj,if_false] at h
      by_cases hi : i = j
      · subst i
        change run C x (switch c (flip c (run C x)) (a (L j))) = _ ∧
          run C x (switch c (flip c (run C x)) (a (R j))) = _
        by_cases ht : x (a (R j)) < x (a (L j)) <;>
          simp [c,switch,flip,h.1,h.2,ht] <;> omega
      · have ll : a (L i) ≠ a (L j) := fun eq => hi (Fin.ext (congrArg (@Fin.val (n+n)) (ha eq)))
        have rr : a (R i) ≠ a (R j) := fun eq => hi (Fin.ext (Nat.add_left_cancel
          (show n+i.val = n+j.val from congrArg Fin.val (ha eq))))
        have kk (z : I) (hl : z ≠ c.1) (hr : z ≠ c.2) (y : I → ℕ) :
            run [c] y z = y z := by
          change y (switch c (flip c y) z) = y z
          cases flip c y <;> simp [switch,Equiv.swap_apply_of_ne_of_ne hl hr]
        rw [kk _ ll (apart ha i j),kk _ (apart ha j i).symm rr]
        simpa only [mem_insert,hi,false_or] using hx x i

end UnitaryQFT.Voting.Sort
