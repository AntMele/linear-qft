import UnitaryQFT.Decoder.GridChoose
import UnitaryQFT.Decoder.VoteExample

/-! Interpretation of the comparison circuit. The first round reads
the supplied parity and locator bits by projection. On every syndrome
of an error set, the output records are exactly the records used in the
forward and backward passes. No sparsity hypothesis is needed here. -/
noncomputable section
namespace UnitaryQFT.Voting.Grid
open LinearQFT LinearQFT.Circuit Finset Partitions
open Encoding hiding Bits
open scoped Classical
variable {u : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {P : Partitions I} {c : Color}

def center (P : Partitions I) (u : ℕ) (j : Place P u) :=
  (mem_image.mp j.2.property).choose

theorem center_eq (P : Partitions I) (u : ℕ) (j : Place P u) :
    P.bucket u j.1 (center P u j) = j.2.val :=
  (mem_image.mp j.2.property).choose_spec.2

def state (P : Partitions I) (u : ℕ) (x : Data I u) : Banks P u :=
  fun j => Locate.bits (x j.1 (center P u j))

theorem state_eq (P : Partitions I) (u : ℕ) (E : Finset I) (c : Color) (i : I) :
    state P u (P.checks E u) (home P u c i) = Locate.bits (P.checks E u c i) := by
  have hh : P.bucket u c (center P u (home P u c i)) = P.bucket u c i :=
    center_eq P u (home P u c i)
  simp only [state,home,checks]
  exact congrArg Locate.bits (congrArg (fun S : Finset I =>
    ∑ j ∈ S, if j ∈ E then (1,P.addr u c j) else (0 : Check u)) hh)

def start (P : Partitions I) (z : P.Side → Bool) : Banks P 1 :=
  fun j => (z (.inl (),j),fun l => z (.inr l,j))

theorem start_proj (P : Partitions I) : Projection (start P) := by
  rintro ⟨j,b|⟨l,b⟩⟩
  · exact .inr ⟨((.inl (),j),b),fun _ => rfl⟩
  · exact .inr ⟨((.inr l,j),b),fun _ => rfl⟩

theorem initial (P : Partitions I) (E : Finset I) :
    start P (indicator (P.sideChecks E)) = state P 1 (P.checks E 1) := by
  funext j
  have hh : P.checks E 1 j.1 (center P 1 j) = P.compact E j := by
    unfold checks compact
    rw [center_eq]
  rw [state,hh]
  simp [start,indicator,sideChecks,places,pack,Locate.bits,Locate.toBit]

def record (P : Partitions I) (u : ℕ) (x : P.Slots u) : Banks P u :=
  fun j => match x j.1 j.2 with
    | none => zeros _
    | some a => (true,packed a)

theorem names_record (x : P.Slots u) (c : Color) (i : I) :
    names (record P u x) c i ↔ x c (P.groupOf u c i) = some (P.addr u c i) := by
  simp only [names,accepts,record,home]
  cases x c (P.groupOf u c i) with
  | none => simp [Rec]
  | some a =>
    simp only [true_and,Option.some.injEq]
    exact ⟨fun he => funext fun l => Locate.bit_inj (congrFun he l),fun he => he ▸ rfl⟩

theorem names_store {E : Finset I} {a : I → Color} (fit : P.Fits u E a)
    (c : Color) (i : I) :
    names (record P u (P.store u E a)) c i ↔ i ∈ E ∧ a i = c := by
  rw [names_record,store]
  split
  next h =>
    obtain ⟨he,hc,hb⟩ := h.choose_spec
    constructor
    · intro heq
      have hh := P.unique u c i h.choose hb (Option.some.inj heq).symm
      exact hh.symm ▸ ⟨he,hc⟩
    · rintro ⟨hi,rfl⟩
      rw [← fit i hi h.choose he hc.symm hb]
  next h =>
    refine iff_of_false (by simp) ?_
    exact fun ⟨he,hc⟩ => h ⟨i,he,hc,P.mem _ _ _⟩

def Blank (z : Banks P u) := ∀ j, (z j).1 ≠ true → z j = zeros _

theorem blank_record (x : P.Slots u) : Blank (record P u x) := by
  intro j
  rw [record]
  cases x j.1 j.2 <;> simp

theorem full {r : Rec u} (hr : r.1 = true) : ∃ a : AddressBits u, accepts r a := by
  have hb : ∀ b : Bool, ∃ z, Locate.toBit z = b := by decide
  choose v hv using hb
  exact ⟨fun l => v (r.2 l),hr,funext fun l => (hv _).symm⟩

theorem exists_name (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u))
    {z : Banks P u} {r : Place P u} (hv : (z r).1 = true) :
    ∃ i, home P u r.1 i = r ∧ names z r.1 i := by
  obtain ⟨c,j⟩ := r
  obtain ⟨a,ha⟩ := full hv
  obtain ⟨⟨i,hi⟩,he⟩ := (P.address c (hs c) j).surjective a
  have hb : P.groupOf u c i = j := by
    obtain ⟨k,_,hk⟩ := mem_image.mp j.property
    apply Subtype.ext
    rw [← hk] at hi ⊢
    exact P.same _ _ _ _ hi
  change P.addr u c i = a at he
  refine ⟨i,congrArg (Sigma.mk c) hb,?_⟩
  change accepts (z (home P u c i)) (P.addr u c i)
  rwa [home,hb,he]

theorem banks_ext (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) {x y : Banks P u}
    (hx : Blank x) (hy : Blank y) (hn : ∀ c i, names x c i ↔ names y c i) : x = y := by
  have hp {z w : Banks P u} (he : ∀ c i, names z c i → names w c i)
      (j : Place P u) (hj : (z j).1 = true) : z j = w j := by
    obtain ⟨i,h,hi⟩ := exists_name hs hj
    have hh := he _ _ hi
    have hz : z (home P u j.1 i) = w (home P u j.1 i) :=
      Prod.ext (hi.1.trans hh.1.symm) (hi.2.trans hh.2.symm)
    rwa [h] at hz
  funext j
  by_cases h : (x j).1 = true
  · exact hp (fun c i => (hn c i).mp) _ h
  by_cases h' : (y j).1 = true
  · exact (hp (fun c i => (hn c i).mpr) _ h').symm
  exact (hx j h).trans (hy j h').symm


theorem state_names (E : Finset I) (i : I) (c : Color) :
    names (state P u (P.checks E u)) c i ↔ c ∈ P.votes u E i := by
  rw [names,state_eq,votes,mem_filter,← checks_report]
  have h : ∀ a : ZMod 2, Locate.toBit a = true ↔ a = 1 := by decide
  simp only [accepts,Locate.bits,h,packed,mem_univ,true_and,Prod.ext_iff,funext_iff,
    Locate.bit_inj.eq_iff]

/-- At every scale the nine-color circuit produces the canonical
packed list of flips, including zeros for all unused records. -/
theorem records_eq (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) (E : Finset I) :
    decideBank 5 (state P u (P.checks E u)) = record P u (P.toRecords u (P.checks E u)) := by
  have hr : P.toRecords u (P.checks E u) =
      P.store u (P.flips u E) (P.voter u E) := by
    simp only [toRecords,checks_report,flips,votes]
    rfl
  rw [hr]
  apply banks_ext hs (decide_zero _ _) (blank_record _)
  intro c i
  have he : candidates (state P u (P.checks E u)) i = P.votes u E i := by
    ext d
    simp only [candidates,mem_filter,mem_univ,true_and,state_names]
  rw [names_decide,names_store (P.flips_fit _ _),he,state_names]
  simp only [flips,voter,mem_filter,mem_univ,true_and]
  refine ⟨fun h => h.2,fun ⟨hv,hl⟩ => ⟨?_,hv,hl⟩⟩
  rw [← hl]
  exact least_mem (card_pos.mp (by omega))

theorem records_bound (hg : ∀ i j, ∀ h : i ≠ j, Nonempty (Layout P u h))
    (hs : ∀ c i, (P.bucket u c i).card = 2^(8*u)) :
    ∃ (f : Banks P u → Banks P u) (g : ℕ), Computes f g ∧
      g * 2^(8*(u/8)) ≤ (5400000 * Fintype.card I) * (1+8*u)^3 ∧
      ∀ E, f (state P u (P.checks E u)) = record P u (P.toRecords u (P.checks E u)) := by
  refine ⟨_,_,decide_cost 5 hg hs,?_,records_eq hs⟩
  unfold price rows bits
  rw [mul_assoc,mul_right_comm _ ((1+8*u)^3),← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))

end UnitaryQFT.Voting.Grid
