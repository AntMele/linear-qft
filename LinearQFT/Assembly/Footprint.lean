import LinearQFT.Assembly.Allocation
import LinearQFT.Circuit.Execution

/-! The exact number of auxiliary positions and bounds on every
physical address field. -/

namespace LinearQFT.Assembly
open Circuit Factory Resource

theorem Good.count {A : Type} [Reg A] {x : Frame A} {S : Set Wire} (h : Good S x)
    (hs : S.Finite) : (S ∪ Set.range x).ncard = S.ncard + width A := by
  have hd : Disjoint S (Set.range x) := Set.disjoint_left.mpr
    (by rintro _ h' ⟨i,rfl⟩; exact h.2 i h')
  rw [Set.ncard_union_eq hd hs (Set.finite_range _), Set.ncard_range_of_injective h.1,
    Nat.card_eq_fintype_card,width]

theorem work_finite (p : ℕ) : (work p).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

theorem available_finite (p h : ℕ) (b : Bool) : (available p h b).Finite :=
  (work_finite p).union (Set.finite_range _)

theorem pool_finite (p h : ℕ) : (pool p h).Finite :=
  (available_finite p h false).union (Set.finite_range _)

theorem work_card (p : ℕ) : (work p).ncard = 2*p+1 := by
  have h1 : Good (Set.range (one carry)) (word padding p) := by
    refine ⟨word_injective _ _,?_⟩
    rintro i ⟨j,hj⟩
    cases hj
  have h2 : Good (Set.range (one carry) ∪ Set.range (word padding p)) (word transfer p) := by
    refine ⟨word_injective _ _,?_⟩
    rintro i (⟨j,hj⟩|⟨j,hj⟩) <;> cases hj
  have h3 : Function.Injective (one carry) := fun i j _ => Subsingleton.elim (α := Unit) i j
  rw [work,h2.count ((Set.finite_range _).union (Set.finite_range _)),
    h1.count (Set.finite_range _),Set.ncard_range_of_injective h3,Nat.card_eq_fintype_card,
    width_word]
  change 1+p+p = _
  omega

theorem pool_card (p h : ℕ) : (pool p h).ncard = 3*(4*h)*p+2*p+1 := by
  rw [pool,(held_free p h false).count (available_finite _ _ _),available,
    (bundle_good _ _ _).count (work_finite _), work_card, wires_width,checks_width]
  ring

theorem total_card (p h n : ℕ) :
    (pool p h ∪ Set.range (word data n)).ncard = n+(3*(4*h)*p+2*p+1) := by
  rw [(data_free _ _ _).count (pool_finite _ _),pool_card,width_word,add_comm]

theorem pool_bound (h p : ℕ) (hp : 0 < p) : (pool p h).ncard ≤ peak (4*h) p := by
  rw [pool_card,peak]; omega

def Register.index : Register → ℕ
  | .payload i _ | .check _ i _ => i
  | _ => 0

def Short (n : ℕ) (u : Wire) := u.bit ≤ n ∧ u.reg.index ≤ n

theorem short_address {p h n : ℕ} (hp : 0 < p) {u : Wire}
    (hu : u ∈ pool p h ∪ Set.range (word data n)) :
    Short (n+peak (4*h) p) u := by
  let k := n+peak (4*h) p
  have hk : p ≤ k ∧ 2*h ≤ k ∧ n ≤ k := by
    unfold k peak
    have := Nat.mul_le_mul_left (3*(4*h)) hp
    omega
  have H {d : ℕ} (i : Fin d) (hd : d ≤ k) : 0+i.val ≤ k := by omega
  rw [pool,available_eq] at hu
  rcases hu with ((((hw|ht)|hu)|hf)|⟨i,rfl⟩)
  · rcases hw with ((⟨j,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩)
    · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
    · exact ⟨H j hk.1,Nat.zero_le _⟩
    · exact ⟨H j hk.1,Nat.zero_le _⟩
  · obtain ⟨j,hj,t,he⟩ := held_tag ht
    refine ⟨?_,by rw [he]; exact hj.le.trans hk.2.1⟩
    rw [held,checks,pair_range] at ht
    rcases ht with (⟨⟨_,i|i⟩,rfl⟩|⟨⟨_,i|i⟩,rfl⟩) <;> exact H i hk.1
  · obtain ⟨j,hj,t,he⟩ := payload_tag hu
    refine ⟨?_,by rw [he]; exact hj.le.trans hk.2.1⟩
    rcases hu with ⟨⟨_,i|i⟩,rfl⟩ <;> exact H i hk.1
  · obtain ⟨j,hj,t,he⟩ := held_tag hf
    refine ⟨?_,by rw [he]; exact hj.le.trans hk.2.1⟩
    rw [held,checks,pair_range] at hf
    rcases hf with (⟨⟨_,i|i⟩,rfl⟩|⟨⟨_,i|i⟩,rfl⟩) <;> exact H i hk.1
  · exact ⟨H i hk.2.2,Nat.zero_le _⟩

end LinearQFT.Assembly
