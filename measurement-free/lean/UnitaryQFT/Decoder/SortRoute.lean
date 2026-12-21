import UnitaryQFT.Decoder.SortCircuit

/-! The sorting network need not be stable. We retain its switch bits
to route each answer back to the record that requested it, including
when several requests have the same key. -/
noncomputable section
namespace UnitaryQFT.Voting.Sort
open LinearQFT LinearQFT.Circuit Encoding

variable {I A B : Type} [Fintype I] [DecidableEq I] [Reg A] [Reg B] {q g : ℕ}

def sorted (C : Net I) (key : A → Word q) (x : I → A) : I → A :=
  x ∘ perm C (keys key x)

def route (C : Net I) (key : A → Word q) (f : (I → A) → I → B) (x : I → A) : I → B :=
  f (sorted C key x) ∘ (perm C (keys key x)).symm

def price (q : ℕ) (A B : Type) [Reg A] [Reg B] :=
  300*(q+1) + width A*360 + width B*360

theorem sorted_cost {key : A → Word q} (hk : Projection key) (C : Net I) :
    Computes (sorted C key) (C.length * (300*(q+1)+width A*360)) := by
  induction C with
  | nil => exact (Computes.proj (Projection.self _)).mono (Nat.zero_le _)
  | cons c C ih =>
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact ((step_cost hk c).map Projection.fst).seq ih

theorem route_cost {key : A → Word q} (hk : Projection key) (C : Net I)
    {f : (I → A) → I → B} (hf : Computes f g) :
    Computes (route C key f) (C.length * price q A B + g) := by
  induction C with
  | nil => exact hf.mono (Nat.le_add_left _ _)
  | cons c C ih =>
    have h := ((step_cost hk c).seq ((ih.pre Projection.fst).pair
      (Computes.proj Projection.snd))).seq (switch_cost B c)
    have he : route (c::C) key f = fun x =>
        route C key f (step key c x).1 ∘ switch c (step key c x).2 := by
      funext x i
      have hh (b : Bool) : (switch c b).symm = switch c b := by cases b <;> simp [switch]
      simp only [route,sorted,step,perm,Function.comp_apply,Equiv.symm_trans_apply,hh]
      rfl
    rw [he,List.length_cons,Nat.succ_mul]
    exact h.mono (by unfold price;omega)

theorem routed_network (u : ℕ) {key : A → Word q} (hk : Projection key) :
    ∃ C : Net (Fin (2^u)), C.length ≤ 2^u*(u+1)^2 ∧
      (∀ x, Monotone (keys key (sorted C key x))) ∧
      Computes (sorted C key) (2^u*(u+1)^2*(300*(q+1)+width A*360)) ∧
      ∀ {g : ℕ} (f : (Fin (2^u) → A) → Fin (2^u) → B), Computes f g →
        Computes (route C key f) (2^u*(u+1)^2*price q A B + g) := by
  obtain ⟨C,hC,hs⟩ := bitonic_network u
  refine ⟨C,hC,fun x => hs (keys key x),(sorted_cost hk C).mono (Nat.mul_le_mul_right _ hC),?_⟩
  intro g f hf
  exact (route_cost hk C hf).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hC) g)

end UnitaryQFT.Voting.Sort
