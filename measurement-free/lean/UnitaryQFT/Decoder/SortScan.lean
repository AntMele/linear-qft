import UnitaryQFT.Decoder.SortLookup

/-! The reverse scan collects one sum per column. Addition may be
word addition for counts or bitwise addition modulo two for locators. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding Finset
variable {q n : ℕ} {A : Type} [Reg A] [AddCommMonoid A]

def Single (x : Fin n → Record q A) :=
  ∀ i j, (x i).2.1 = false → (x j).2.1 = false → (x i).1 = (x j).1 → i = j

def rest (x : Fin n → Record q A) (i : Fin n) :=
  ∑ j ∈ univ.filter (fun j => i ≤ j ∧ (x j).1 = (x i).1), (x j).2.2

omit [Reg A] [AddCommMonoid A] in
theorem prior {x : Fin n → Record q A} (hs : Monotone (keys tag x)) (hu : Single x)
    (i j : Fin n) (hl : (x j).2.1 = false) (he : (x i).1 = (x j).1) : j ≤ i := by
  by_contra! h
  have ha := hs h.le
  cases hb : (x i).2.1 with
  | false => exact h.ne (hu i j hb hl he)
  | true => simp [keys,tag_val,hb,hl,he] at ha

omit [Reg A] in
theorem rest_step {x : Fin n → Record q A} (hs : Monotone (keys tag x))
    (hv : Valid x (fun _ => 0)) (hu : Single x)
    (i j : Fin n) (hj : i.val+1 = j.val) :
    rest x i = (x i).2.2 + if (x j).2.1 then rest x j else 0 := by
  let tail := univ.filter (fun k => j ≤ k ∧ (x k).1 = (x i).1)
  have he : univ.filter (fun k => i ≤ k ∧ (x k).1 = (x i).1) = insert i tail := by
    ext k
    simp only [tail,mem_filter,mem_univ,true_and,mem_insert]
    by_cases h : k = i
    · simp [h]
    · have hie : i ≤ k ↔ j ≤ k := by omega
      simp [h,hie]
  rw [rest,he,sum_insert (by simp [tail];omega)]
  cases hb : (x j).2.1 with
  | true =>
    obtain ⟨k,hk,h⟩ := before hs hv j hb
    have hh : k = i := by omega
    subst k
    simp [rest,tail,h]
  | false =>
    have hh : tail = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨hjk,heq⟩ := (mem_filter.mp hk).2
      have h₁ := hs (show i ≤ j by omega)
      have h₂ := hs hjk
      have hne : (x i).1 ≠ (x j).1 := fun h => (not_le_of_gt (show i < j by omega))
        (prior hs hu i j hb h)
      have hne' := fun h => hne (ZMod.val_injective _ h)
      simp only [keys,tag_val,heq] at h₁ h₂
      split_ifs at h₁ h₂ <;> exact hne' (by omega)
    simp [hh]

theorem reverse_aux {g : ℕ} (hadd : Computes (fun z : A × A => z.1 + z.2) g)
    (q n : ℕ) (s : ℕ) (hs : s ≤ n) :
    ∃ F : (Fin n → Record q A) → Fin n → A,
      Computes F (s * (width A*180 + g)) ∧ ∀ x,
        Monotone (keys tag x) → Valid x (fun _ => 0) → Single x →
          ∀ i : Fin n, n ≤ i.val+s → F x i = rest x i := by
  induction s with
  | zero =>
    exact ⟨_,(Computes.proj (Projection.const (zeros (Fin n → A)))).mono (Nat.zero_le _),
      fun _ _ _ _ i h => (not_le_of_gt i.isLt h).elim⟩
  | succ s ih =>
    obtain ⟨F,hF,h⟩ := ih (by omega)
    let i : Fin n := ⟨n-(s+1),by omega⟩
    have hi : n = i.val+s+1 := by simp only [i];omega
    let T := (Fin n → A) × (Fin n → Record q A)
    have hw : Projection (fun z : T => (z.2 i).2.2) :=
      Projection.snd.comp (Projection.snd.comp ((get_proj i).comp Projection.snd))
    have aux : ∃ f : T → A, Computes f (width A*180 + g) ∧ ∀ x,
        Monotone (keys tag x) → Valid x (fun _ => 0) → Single x →
          f (F x,x) = rest x i := by
      by_cases hj : i.val+1 < n
      · let j : Fin n := ⟨_,hj⟩
        have hb : Projection (fun z : T => (z.2 j).2.1) :=
          Projection.fst.comp (Projection.snd.comp ((get_proj j).comp Projection.snd))
        have hv : Projection (fun z : T => z.1 j) := (get_proj _).comp Projection.fst
        have hc := choose_cost hb hv (Projection.const 0)
        refine ⟨_,(((Computes.proj hw).pair hc).seq hadd).mono (by omega),?_⟩
        intro x ho hv hu
        have he : i.val+1 = j.val := rfl
        simp only [rest_step ho hv hu i j he,h x ho hv hu j (by omega)]
      · refine ⟨_,(Computes.proj hw).mono (Nat.zero_le _),?_⟩
        intro x _ _ _
        have hh : univ.filter (fun k => i ≤ k ∧ (x k).1 = (x i).1) = {i} := by
          ext k
          simp only [mem_filter,mem_univ,true_and,mem_singleton]
          exact ⟨fun h => by omega,fun he => by simp [he]⟩
        simp only [rest,hh,sum_singleton]
    obtain ⟨f,hf,hx⟩ := aux
    let patch (z : (Fin n → A) × A) (k : Fin n) := if k = i then z.2 else z.1 k
    have hp : Projection patch := by
      rintro ⟨k,l⟩
      by_cases he : k = i
      · exact .inr ⟨.inr l,fun _ => by simp [patch,he]⟩
      · exact .inr ⟨.inl (k,l),fun _ => by simp [patch,he]⟩
    have hc := (hF.pair (Computes.proj (Projection.self _))).seq
      (((Computes.proj Projection.fst).pair hf).map hp)
    refine ⟨_,hc.mono (by rw [Nat.succ_mul];omega),?_⟩
    intro x ho hv hu k hk
    by_cases he : k = i
    · subst k
      simp only [patch,if_true,hx x ho hv hu]
    · simp only [patch,if_neg he]
      exact h x ho hv hu k (by omega)

variable {I : Type} [Fintype I] [DecidableEq I]

def send (x : I → Word q × A) : Word q ⊕ I → Record q A
  | .inl a => (a,false,0)
  | .inr i => ((x i).1,true,(x i).2)

theorem send_proj {J : Type} [Fintype J] [DecidableEq J] (e : J → Word q ⊕ I) :
    Projection (fun x : I → Word q × A => send x ∘ e) := by
  rintro ⟨i,j⟩
  have hp : Projection (fun x : I → Word q × A => send x (e i)) := by
    cases e i with
    | inl a => exact Projection.const (a,false,0)
    | inr k =>
      exact projPair (Projection.fst.comp (get_proj k))
        (projPair (Projection.const true) (Projection.snd.comp (get_proj k)))
  exact hp j

omit [Reg A] [Fintype I] [DecidableEq I] in
theorem send_valid (e : Fin n ≃ (Word q ⊕ I)) (x : I → Word q × A) :
    Valid (send x ∘ e) (fun _ => 0) ∧ Single (send x ∘ e) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro a
    refine ⟨e.symm (.inl a),?_⟩
    simp [send]
  · intro i
    cases h : e i <;> simp [h,send]
  · intro i j
    cases h : e i <;> cases k : e j <;> simp [h,k,send]
    intro he
    exact e.injective (by rw [h,k,he])

def collect (x : I → Word q × A) (a : Word q) :=
  ∑ i ∈ univ.filter (fun i => (x i).1 = a), (x i).2

omit [Reg A] [DecidableEq I] in
theorem header_sum (e : Fin n ≃ (Word q ⊕ I)) (x : I → Word q × A)
    (hs : Monotone (keys tag (send x ∘ e))) (a : Word q) :
    rest (send x ∘ e) (e.symm (.inl a)) = collect x a := by
  let y := send x ∘ e
  let i := e.symm (.inl a)
  have he : y i = (a,false,0) := by simp [i,y,send]
  have ha : univ.filter (fun k => i ≤ k ∧ (y k).1 = (y i).1) =
      univ.filter (fun k => (y k).1 = a) := by
    ext k
    simp only [mem_filter,mem_univ,true_and]
    have hh : (y i).1 = a := by rw [he]
    rw [hh]
    exact ⟨And.right,fun h => ⟨prior hs (send_valid e x).2 k i (by rw [show send x ∘ e = y from rfl,he])
      (h.trans hh.symm),h⟩⟩
  change rest y i = _
  rw [rest,ha,sum_filter]
  let F (z : Word q ⊕ I) := if (send x z).1 = a then (send x z).2.2 else 0
  change ∑ j, F (e j) = _
  rw [Equiv.sum_comp e F, Fintype.sum_sum_type]
  simp [F,send,collect,sum_filter]

/-- Reverse routing for arbitrary additive payloads. Its cost includes
the reverse scan and all swaps used to return the aggregate to its header. -/
theorem collect_cost {g : ℕ} (hadd : Computes (fun z : A × A => z.1 + z.2) g)
    (hi : Fintype.card I = 2^q) :
    Computes (collect (q:=q) (I:=I) (A:=A))
      (10000 * 2^q * (q+1)^2 * (q+1+width A) + 2^(q+1)*g) := by
  let J := Fin (2^(q+1))
  let e : J ≃ (Word q ⊕ I) := Fintype.equivOfCardEq (by
    simp only [J,Fintype.card_fin,Fintype.card_sum,card_word,hi,pow_succ,mul_two])
  obtain ⟨C,_,hs,_,hc⟩ := routed_network (B:=A) (q+1) (tag_proj (A:=A) (q:=q))
  obtain ⟨F,hF,h⟩ := reverse_aux hadd q (2^(q+1)) (2^(q+1)) le_rfl
  have hr : Projection (fun y : J → A => fun a : Word q => y (e.symm (.inl a))) :=
    fun p => .inr ⟨(e.symm (.inl p.1),p.2),fun _ => rfl⟩
  have ht := ((hc F hF).pre (send_proj e)).map hr
  have bound : 2^(q+1)*(q+1+1)^2 * price (q+1) (Record q A) A + 2^(q+1)*(width A*180 + g) ≤
      10000 * 2^q * (q+1)^2 * (q+1+width A) + 2^(q+1)*g := by
    rw [mul_add (2^(q+1)) (width A*180),← add_assoc]
    apply Nat.add_le_add_right
    simp only [price,Record,width_prod,width_word,width_bool,pow_succ _ q]
    generalize 2^q = n
    generalize width A = m
    ring_nf
    gcongr <;> omega
  convert ht.mono bound using 1
  funext x a
  let y := send x ∘ e
  let π := perm C (keys tag y)
  obtain ⟨hv,hu⟩ := send_valid (π.trans e) x
  let i := π.symm (e.symm (.inl a))
  change collect x a = F (sorted C tag y) i
  rw [h _ (hs y) hv hu i (by omega)]
  exact (header_sum (π.trans e) x (hs y) a).symm

end UnitaryQFT.Voting.Sort
