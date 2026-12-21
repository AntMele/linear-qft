import UnitaryQFT.Decoder.SortNetwork

/-! Split a bitonic block into two smaller bitonic blocks, with every
key in the first at most every key in the second. Recursively merging
these blocks in parallel gives the sorted output. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open Finset
variable {I : Type} [DecidableEq I] {n : ℕ} {a : Fin (n+n) → I}

omit [DecidableEq I] in
theorem li (ha : Function.Injective a) : Function.Injective (fun i => a (L i)) :=
  fun _ _ h => Fin.ext (congrArg (@Fin.val (n+n)) (ha h))

omit [DecidableEq I] in
theorem ri (ha : Function.Injective a) : Function.Injective (fun i => a (R i)) :=
  fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (n+n)) (ha h)))

omit [DecidableEq I] in
theorem join {A B C : Net I} (ha : Inside a A)
    (hb : Inside (fun i => a (L i)) B) (hc : Inside (fun i => a (R i)) C) :
    Inside a (A ++ B ++ C) := by
  intro c h
  simp only [List.mem_append] at h
  rcases h with (h|h)|h
  · exact ha c h
  · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hb c h
    exact ⟨⟨_,hj⟩,⟨_,hk⟩⟩
  · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hc c h
    exact ⟨⟨_,hj⟩,⟨_,hk⟩⟩

theorem halved {u : ℕ} (hn : n = 2^u) {e : Fin n → I} (he : Function.Injective e) :
    ∃ C : Net I, C.length ≤ n*u ∧ Inside e C ∧
      ∀ x : I → ℕ, Bitonic (fun i => x (e i)) → Monotone (fun i => run C x (e i)) := by
  induction u generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    subst n
    exact ⟨[],by simp,by simp [Inside],fun _ _ i j _ => le_of_eq (by rw [Subsingleton.elim i j])⟩
  | succ u ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    obtain ⟨A,hA,hI,hx⟩ := layer he univ
    obtain ⟨B,hB,hJ,hy⟩ := ih rfl (li he)
    obtain ⟨C,hC,hK,hz⟩ := ih rfl (ri he)
    refine ⟨A ++ B ++ C,?_,join hI hJ hK,?_⟩
    · simp only [List.length_append,hA,card_univ,Fintype.card_fin]
      rw [mul_add,mul_one,add_mul]
      linarith only [hB,hC,Nat.zero_le (2^u)]
    intro x h
    let y := run A x
    let z := run B y
    have low (i : Fin (2^u)) : y (e (L i)) = min (x (e (L i))) (x (e (R i))) := by
      simpa using (hx x i).1
    have high (i : Fin (2^u)) : y (e (R i)) = max (x (e (L i))) (x (e (R i))) := by
      simpa using (hx x i).2
    have hz' (i : Fin (2^u)) : z (e (R i)) = y (e (R i)) :=
      outside hJ y _ (fun j => apart he j i)
    have hL := hy y (by
      intro t
      simp only [low,le_min_iff]
      exact low_cyclic (h t))
    have hR := hz z (by
      intro t
      simp only [hz',high,le_max_iff]
      exact high_cyclic (h t))
    have left (i : Fin (2^u)) : run C z (e (L i)) = z (e (L i)) :=
      outside hK z _ (fun j => (apart he i j).symm)
    rw [append,append]
    intro i j ij
    change run C z (e i) ≤ run C z (e j)
    rcases sides i with ⟨i,rfl⟩|⟨i,rfl⟩ <;> rcases sides j with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [left,left]
      exact hL (show i ≤ j from ij)
    · rw [left]
      obtain ⟨s,hs⟩ := inside hJ y i
      obtain ⟨r,hr⟩ := inside hK z j
      change z (e (L i)) = y (e (L s)) at hs
      rw [hs,hr,hz',high,le_max_iff]
      exact separated (h _) s r (le_min_iff.mp (low s).le)
    · simp only [Fin.le_def,R,L] at ij
      omega
    · exact hR (show i ≤ j from Nat.le_of_add_le_add_left ij)

theorem build {u : ℕ} (hn : n = 2^u) {e : Fin n → I} (he : Function.Injective e) :
    ∃ C : Net I, C.length ≤ n*(u+1)^2 ∧ Inside e C ∧
      ∀ x : I → ℕ, Monotone (fun i => run C x (e i)) := by
  induction u generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    subst n
    exact ⟨[],by simp,by simp [Inside],fun _ i j _ => le_of_eq (by rw [Subsingleton.elim i j])⟩
  | succ u ih =>
    rw [pow_succ,mul_two] at hn
    subst n
    obtain ⟨B,hB,hJ,hy⟩ := ih rfl (li he)
    obtain ⟨C,hC,hK,hz⟩ := ih rfl ((ri he).comp Fin.revPerm.injective)
    obtain ⟨A,hA,hI,hx⟩ := halved (u := u+1) (by rw [pow_succ,mul_two]) he
    refine ⟨B ++ C ++ A,?_,?_,?_⟩
    · simp only [List.length_append]
      nlinarith only [hA,hB,hC,Nat.zero_le (2^u * u),Nat.zero_le (2^u)]
    · intro c h
      simp only [List.mem_append] at h
      rcases h with (h|h)|h
      · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hJ c h
        exact ⟨⟨_,hj⟩,⟨_,hk⟩⟩
      · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := hK c h
        exact ⟨⟨_,hj⟩,⟨_,hk⟩⟩
      · exact hI c h
    intro x
    rw [append,append]
    apply hx
    apply peak
    · intro i j ij
      have hh (i : Fin (2^u)) := outside hK (run B x) (e (L i))
        (fun j => (apart he i (Fin.revPerm j)).symm)
      simp only [hh]
      exact hy x ij
    · intro i j ij
      have ht := hz (run B x) (show j.rev ≤ i.rev by simp [Fin.le_def,Fin.val_rev];omega)
      simpa only [Function.comp_apply,Fin.revPerm_apply,Fin.rev_rev] using ht

theorem bitonic_network (u : ℕ) :
    ∃ C : Net (Fin (2^u)), C.length ≤ 2^u*(u+1)^2 ∧ ∀ x, Monotone (run C x) := by
  obtain ⟨C,h,_,hs⟩ := build (u:=u) rfl (Function.injective_id (α := Fin (2^u)))
  exact ⟨C,h,hs⟩

end UnitaryQFT.Voting.Sort
