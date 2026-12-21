import UnitaryQFT.Decoder.Peel

/-! Reconstruction in Appendix F. A record occupies one local address
and one validity bit per bucket. Here we verify the stored data and the
backward recursion on the common success event. These equations do not
count the gates for routing the records. -/

noncomputable section
namespace UnitaryQFT.Voting.Partitions
open LinearQFT Finset
open scoped symmDiff

variable {I : Type} [Fintype I] [DecidableEq I] {s u v t : ℕ} (P : Partitions I)

abbrev Slots (s : ℕ) := (c : Color) → P.Layers s c → Option (AddressBits s)

def store (s : ℕ) (E : Finset I) (a : I → Color) : P.Slots s :=
  fun c r =>
    if h : ∃ i ∈ E, a i = c ∧ i ∈ r.val then some (P.addr s c h.choose) else none

def expand (s : ℕ) (z : P.Slots s) : Finset I :=
  univ.filter fun i => ∃ c, z c (P.groupOf s c i) = some (P.addr s c i)

theorem expand_store {E : Finset I} {a : I → Color} (h : P.Fits s E a) :
    P.expand s (P.store s E a) = E := by
  ext i
  rw [expand,mem_filter]
  constructor
  · rintro ⟨_,c,hc⟩
    unfold store at hc
    split at hc
    next hi =>
      obtain ⟨hj,_,hb⟩ := hi.choose_spec
      have he := P.unique s c i hi.choose hb (Option.some.inj hc).symm
      exact he.symm ▸ hj
    next => contradiction
  · intro hi
    refine ⟨mem_univ _,a i,?_⟩
    have hex : ∃ j ∈ E, a j = a i ∧ j ∈ (P.groupOf s (a i) i).val :=
      ⟨i,hi,rfl,P.mem _ _ _⟩
    obtain ⟨hj,ha,hb⟩ := hex.choose_spec
    rw [store,dif_pos hex,← h i hi hex.choose hj ha.symm hb]

/-- Every residual set on the common success event admits a compact
description at the next scale. -/
theorem residual_store (D : P.Refinement) {E : Finset I}
    (good : P.bad E t = ∅) (hu : u ≤ t) :
    let S := P.residual E u
    P.expand (u+1) (P.store (u+1) S (P.assign u (t-u) S)) = S := by
  apply P.expand_store
  apply P.assign_fit D (P.residual_subset _ _)
  rwa [Nat.add_sub_of_le hu]

/-- We start with an empty list after the final round. The list
passed down from scale u+2 and the stored flips at scale u+1 are
combined by symmetric difference before reassignment. -/
def backward (t : ℕ) (changes : (u : ℕ) → P.Slots (u+1)) :
    (u : ℕ) → ℕ → P.Slots (u+1)
  | _, 0 => fun _ _ => none
  | u, n+1 =>
    let S := P.expand (u+2) (backward t changes (u+1) n) ∆ P.expand (u+1) (changes u)
    P.store (u+1) S (P.assign u (t-u) S)

theorem backward_eq (D : P.Refinement) {E : Finset I} (good : P.bad E t = ∅)
    (changes : (u : ℕ) → P.Slots (u+1))
    (hf : ∀ u < t, P.expand (u+1) (changes u) = P.flips (u+1) (P.residual E u))
    {n : ℕ} (hn : u+n = t) :
    P.expand (u+1) (P.backward t changes u n) = P.residual E u := by
  induction n generalizing u with
  | zero =>
    rw [Nat.add_zero] at hn
    subst u
    have h := P.residual_subset E t
    rw [good] at h
    simp [backward,expand,subset_empty.mp h]
  | succ n ih =>
    have he : P.residual E (u+1) ∆ P.flips (u+1) (P.residual E u) = P.residual E u := by
      simp [residual,flips]
    rw [backward]
    simp only [ih (show u+1+n = t by omega),hf u (by omega),he]
    exact P.residual_store D good (by omega)

abbrev History (I : Type) := (u : ℕ) → Color → I → Check u

def selectVotes (C : History I) (Y : Finset I) (u : ℕ) (i : I) :=
  univ.filter fun c => P.checks (P.decode C Y u) (u+1) c i + C (u+1) c i =
    (1,P.addr (u+1) c i)

def records (C : History I) (Y : Finset I) (u : ℕ) : P.Slots (u+1) :=
  P.store (u+1) (univ.filter fun i => 5 ≤ (P.selectVotes C Y u i).card)
    (fun i => least (P.selectVotes C Y u i))

theorem records_eq (D : P.Refinement) (X E : Finset I) (u : ℕ) :
    P.expand (u+1) (P.records (D.merge (P.checks X 1)) (X ∆ E) u) =
      P.flips (u+1) (P.residual E u) := by
  have he : P.selectVotes (D.merge (P.checks X 1)) (X ∆ E) u =
      P.votes (u+1) (P.residual E u) := by
    funext i
    refine filter_congr fun c _ => ?_
    rw [decode_first,D.merge_eq,← checks_xor]
    simp [symmDiff_comm X (P.residual E u),checks_report]
  rw [records,he]
  exact P.expand_store (P.flips_fit _ _)

/-- We need just one list per round, then the received word to undo
the recovered flips. The list lengths do not depend on the input. -/
def compactDecode (C : History I) (Y : Finset I) (t : ℕ) :=
  Y ∆ P.expand 1 (P.backward t (P.records C Y) 0 t)

theorem compact_correct (D : P.Refinement) (X E : Finset I) (good : P.bad E t = ∅) :
    P.compactDecode (D.merge (P.checks X 1)) (X ∆ E) t = X := by
  unfold compactDecode
  have hb := P.backward_eq D good _ (fun u _ => P.records_eq D X E u) (u:=0) (n:=t)
    (Nat.zero_add _)
  simp [hb,residual]

end UnitaryQFT.Voting.Partitions
