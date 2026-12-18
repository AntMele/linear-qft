import LinearQFT.Tables.Push

/-! A source contributes its index to a set of destinations. Several
paths to the same destination still produce exactly one entry. -/

namespace LinearQFT.DecodeRAM
open Decoder Finset RAM RAM.Expr RAM.Cmd

variable {m n h p d D : ℕ} {a : Mem} {l : Env} {values lens : Bank}
    {S : Fin n → Mask m} {i : Fin m} {j : Fin n}

def send (S : Fin n → Mask m) (i : Fin m) (T : Mask n) (j : Fin n) :=
  if j ∈ T then insert i (S j) else S j

theorem mem_send (T : Mask n) (k : Fin m) :
    k ∈ send S i T j ↔ (k = i ∧ j ∈ T) ∨ k ∈ S j := by
  by_cases hj : j ∈ T <;> simp [send,hj]

@[simp] theorem send_empty : send S i ∅ = S := by funext j; simp [send]

theorem send_one : send S i {j} = receive S i j := by
  funext k
  by_cases he : k = j
  · subst k; simp [receive,send]
  · simp [receive,send,he]

theorem send_union (R T : Mask n) : send S i (R ∪ T) = send (send S i R) i T := by
  funext j
  ext k
  simp only [mem_send,mem_union]
  tauto

def Ordered (S : Fin n → Mask m) (i : Fin m) := ∀ j, ∀ z ∈ S j, z ≤ i

theorem Ordered.send (ho : Ordered S i) (T : Mask n) : Ordered (DecodeRAM.send S i T) i := by
  intro j z hz
  rcases (mem_send _ _).mp hz with ⟨rfl,_⟩|hh
  · exact le_rfl
  · exact ho _ _ hh

def before (R : Fin n → Mask m) (t : ℕ) (j : Fin n) := (R j).filter (·.val < t)

theorem before_ordered (R : Fin n → Mask m) (i : Fin m) : Ordered (before R i) i :=
  fun _ _ hz => (mem_filter.mp hz).2.le

theorem send_step (R : Fin n → Mask m) (T : Fin m → Mask n)
    (ht : ∀ i j, j ∈ T i ↔ i ∈ R j) (i : Fin m) :
    send (before R i) i (T i) = before R (i.val+1) := by
  funext j
  ext k
  simp only [mem_send, ht, before, mem_filter]
  by_cases he : k = i
  · subst k; simp
  · have hh := Fin.val_injective.ne he
    simp only [he,false_and,false_or]
    exact and_congr_right fun _ => by omega

theorem before_end (R : Fin n → Mask m) : before R m = R := by
  funext j
  ext k
  simp [before]

def gather (lens : Bank) (N : Dim) (body : Code) :=
  tab lens 0 .slot N 0 ▷ loop .msg .m body

/-- A common loop invariant for constructing both the row table and the
list of variables affected by a flip. -/
theorem gather_spec (s : Shape Dim) (hM : s.extent .m = m) (N : Dim)
    (hN : s.extent N = n) (R : Fin n → Mask m) (T : Fin m → Mask n)
    (ht : ∀ i j, j ∈ T i ↔ i ∈ R j) (a : Mem) (l : Env) (body : Code)
    (step : ∀ (i : Fin m) b,
      Other values lens a b → Stored b values lens (before R i) →
      let c := body.exec s (Function.update l .msg i.val) b
      Other values lens b c ∧ Stored c values lens (send (before R i) i (T i))) :
    let b := (gather lens N body).exec s l a
    Other values lens a b ∧ Stored b values lens R := by
  let I := fun t b => Other values lens a b ∧ Stored b values lens (before R t)
  have he : I (s.extent .m) ((gather lens N body).exec s l a) := by
    rw [gather,exec]
    apply loop_spec I
    · refine ⟨fun _ _ hn => tab_frame hn,?_,?_⟩
      · intro j
        simp [hasSet_iff,HasList,before]
      · intro j
        rw [tab_value eval_zero (show j.val < s.extent N by rw [hN]; exact j.isLt)]
        simp [before]
    intro t b ht' hb
    let i : Fin m := ⟨t,by omega⟩
    obtain ⟨hf,hs⟩ := step i b hb.1 hb.2
    rw [send_step _ _ ht] at hs
    exact ⟨hb.1.trans hf,hs⟩
  rw [hM] at he
  simpa only [I,before_end] using he

def scan (u : Mask m) (t : ℕ) := (univ.filter fun k : Fin u.card =>
  k.val < t).image (u.orderEmbOfFin rfl)

theorem scan_zero (u : Mask m) : scan u 0 = ∅ := initial_zero u

theorem scan_end (u : Mask m) {N : ℕ} (hN : u.card ≤ N) : scan u N = u := by
  have hh : scan u N = scan u u.card := by
    simp only [scan, show ∀ k : Fin u.card, k.val < N from fun k => k.isLt.trans_le hN,
      Fin.isLt]
  exact hh.trans (initial_end u)

theorem scan_step (u : Mask m) {t : ℕ} (ht : t < u.card) :
    scan u (t+1) = scan u t ∪ {u.orderEmbOfFin rfl ⟨t,ht⟩} := by
  ext j
  simp only [scan,mem_image,mem_filter,mem_univ,true_and,mem_union,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he|hl
    · exact .inr (congrArg _ (Fin.ext he))
    exact .inl ⟨i,hl,rfl⟩
  · rintro (⟨i,hi,rfl⟩|rfl)
    · exact ⟨i,by omega,rfl⟩
    exact ⟨⟨t,ht⟩,by simp,rfl⟩

end LinearQFT.DecodeRAM
