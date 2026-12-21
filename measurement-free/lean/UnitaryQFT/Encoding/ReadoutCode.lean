import UnitaryQFT.Encoding.ReadoutMatrix

/-! Integer lift of the first-scale checks and the recursion in Appendix F.
Every check row reads at most 256 input bits. For each recursive step
we count those wires, the systematic rows and the padding. -/
noncomputable section
namespace UnitaryQFT.Readout.Lift
open Encoding LinearQFT Matrix Finset Voting Batch
open scoped symmDiff

variable {I J R Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype R] [DecidableEq R] [Fintype Y] [DecidableEq Y] {k g l t : ℕ}

def checkEntry (Q : Partitions I) (r : Location × Q.Rows) (i : I) : ZMod 2 :=
  Voting.pack (1,Q.addr 1 r.2.1 i) r.1

def checks (Q : Partitions I) : Matrix (Location × Q.Rows) I ℤ :=
  Matrix.of fun r i => if i ∈ r.2.2.val ∧ checkEntry Q r i ≠ 0 then 1 else 0

theorem checks_binary (Q : Partitions I) : ∀ i j, checks Q i j = 0 ∨ checks Q i j = 1 := by
  intro i j
  simp [checks]
  tauto

theorem check_wires (Q : Partitions I) (h : ∀ c i, (Q.bucket 1 c i).card = 256) :
    wires (checks Q) ≤ 81*Fintype.card I := by
  have hc : Fintype.card Location = 9 := by simp [Location]
  have ht : 81*Fintype.card I = ∑ _ : Location × Q.Rows, (256:ℕ) := by
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,hc,Nat.cast_id,mul_comm _ 256]
    exact (Q.row_count h).symm
  rw [wires,sum_comm,ht]
  refine sum_le_sum fun r _ => ?_
  have hcard : r.2.2.val.card = 256 := by
    obtain ⟨i,_,he⟩ := mem_image.mp r.2.2.property
    rw [← he,h]
  calc
    _ ≤ ∑ j : I, if j ∈ r.2.2.val then (1:ℕ) else 0 := by
      refine sum_le_sum fun j _ => ?_
      unfold checks
      rw [Matrix.of_apply]
      split_ifs <;> first | decide | tauto
    _ = _ := by simp [hcard]

omit [Fintype I] in
private theorem pack_sum (S : Finset I) (w : I → Partitions.Check 1) (r : Location) :
    Voting.pack (∑ i ∈ S, w i) r = ∑ i ∈ S, Voting.pack (w i) r := by
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; cases r <;> rfl
  | @insert i S hi ih => rw [sum_insert hi,pack_add,Pi.add_apply,ih,sum_insert hi]

theorem check_binary_map (Q : Partitions I) [DecidableEq (Location × Q.Rows)] :
    Binary (checks Q) (fun X => places (fun r => Voting.pack (Q.compact X r.2) r.1)) := by
  intro X
  rw [places_back]
  funext r
  rw [mulVec,dotProduct,Partitions.compact,pack_sum]
  have h0 : Voting.pack 0 r.1 = 0 := by cases r.1 <;> rfl
  rw [← sum_subset (subset_univ r.2.2.val) (by intro i _ hn; simp [checks,hn])]
  refine sum_congr rfl fun i hi => ?_
  have hbit := (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (checkEntry Q r i)
  rcases hbit with he | he <;> by_cases hx : i ∈ X <;>
    simp [checks,fromPlaces,hx,hi,h0,he] <;> exact he.symm

/-- A binary check matrix with the required sparsity and Boolean circuit. -/
def SparseChecks (H : Checks k I R) : Prop :=
  Computes (fun x => indicator (H.enc (support x))) (405 * Fintype.card I) ∧
  ∃ A : Matrix R I ℤ, (∀ i j, A i j = 0 ∨ A i j = 1) ∧
    Binary A H.enc ∧ wires A ≤ 81*Fintype.card I

open Decoder in
theorem sparse_checks (ht : 1 ≤ t) (hk : 0 < k) (hkt : k ≤ 2^(2^t)) :
    ∃ (I R : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R) (_ : DecidableEq R),
      Fintype.card I = 2^(128*(t*(t+1))) ∧
      256 * Fintype.card R = 81 * Fintype.card I ∧
      ∃ H : Checks k I R, SparseChecks H := by
  classical
  letI : Fintype ColorField := Fintype.ofFinite _
  obtain ⟨Q,m,⟨D⟩,sep,hb⟩ := concrete t
  let R := Location × Q.Rows
  let enc := fun (X : Finset (Position t)) (r : R) => Voting.pack (Q.compact X r.2) r.1
  let read := fun (y : R → ZMod 2) => Q.read (fun r => Voting.unpack (fun i => y (i,r)))
  let dec := fun y Y => Q.decode (D.merge (read y)) Y t
  refine ⟨Position t,R,inferInstance,inferInstance,inferInstance,inferInstance,
    position_count _,?_,⟨fun X => places (enc X),fun Y => dec (fromPlaces Y),?_,?_⟩,?_⟩
  · have hc : Fintype.card Location = 9 := by simp [Location]
    rw [Fintype.card_prod,hc]
    exact Q.row_count (hb 1 ht)
  · intro X E
    rw [← places_add]
    apply congrArg places
    funext r
    simp only [enc,Q.compact_xor,Pi.add_apply,pack_add]
  · intro P hp
    simp only [places_back]
    exact Partitions.first_failure D sep P hp hk hkt
  · refine ⟨?_, checks Q,checks_binary Q,check_binary_map Q,check_wires Q (hb 1 ht)⟩
    · unfold indicator
      simp only [places,mem_filter,mem_univ,true_and]
      exact Q.compute_compact (hb 1 ht)

/-- The integer and Boolean networks implement the same code. -/
theorem recursive_lift {J R : Type} [Fintype J] [DecidableEq J]
    [Fintype R] [DecidableEq R] (H : Checks k J R)
    (hH : SparseChecks H)
    (hj : 0 < Fintype.card J) (hr : 256 * Fintype.card R = 81 * Fintype.card J)
    (hk : 0 < k) (hl : k ≤ 2^l) (hb : 2*Fintype.card J*(2*l+1)^2 ≤ k)
    (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (he : Fintype.card I = n) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y),
      Fintype.card Y ≤ 3*n+k ∧ ∃ (C : Code k I Y) (M : Matrix Y I ℤ),
        Both M (84*Fintype.card Y) ∧ Binary M C.enc ∧
        Computes (fun x => indicator (C.enc (support x))) (405*Fintype.card Y) ∧
        ∀ b : ℕ, H.cost b →
          Computes (fun x => indicator (C.dec (support x))) (b*Fintype.card Y + 10000*k) := by
  obtain ⟨hc,A,hA,hAn,hAc⟩ := hH
  induction n using Nat.strong_induction_on generalizing I with
  | h n ih =>
    by_cases h : 2*Fintype.card J ≤ n
    · obtain ⟨g,ha,hg,hw⟩ := group_sizes hj h hr
      have hi : Fintype.card I ≤ Fintype.card (Fin g × J) := by
        rwa [he,Fintype.card_prod,Fintype.card_fin]
      obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le hi
      obtain ⟨Y,fy,dy,hs,C,M,hm,hM,hC,hD⟩ := ih _ hg (Fin g × R) (by simp)
      let D := protectedCode H C
      obtain ⟨N,hn,hN⟩ := protect_network H C hA hAn hAc hm hM a
      refine ⟨_,_,_,?_,D.shorten a,N,hn,hN,?_,?_⟩
      · rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        omega
      · apply (fast_shorten a D (fast_protect H C hc hC)).mono
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        exact le_of_eq (by ring)
      · intro b hb'
        apply (decode_shorten a D (decode_protect H C hb' (hD b hb'))).mono
        rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
        exact le_of_eq (by ring)
    · have hsmall : n*(2*l+1)^2 ≤ k :=
        (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans hb
      obtain ⟨M,hm,hM⟩ := repeat_network I hk hl
      refine ⟨_,_,_,?_,Repeat.code I hk hl,M,hm.mono (by omega),hM,
        (fast_repetition I hk hl).mono (Nat.zero_le _),?_⟩
      · rw [Fintype.card_prod,Fintype.card_fin,he]
        exact ((Nat.mul_le_mul_left n (by nlinarith : 2*l+1 ≤ (2*l+1)^2)).trans hsmall).trans
          (by omega)
      · intro b _
        apply (majority_cost I l).mono
        rw [he,Nat.mul_assoc]
        exact (Nat.mul_le_mul_left _ hsmall).trans (by omega)

end UnitaryQFT.Readout.Lift
