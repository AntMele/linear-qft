import HexagonV2.Lookup.Contract

/-!
# Accounting for circuits on a common scale

Composition adds coefficients. Replicating a circuit on independent
rows increases the gate scale while keeping the depth scale fixed.
-/

noncomputable section
namespace HexagonV2.Lookup
open LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic HexagonV2.Marks
open UnitaryQFT.Preprocessing.Wired.Order UnitaryQFT.Voting.Sort

variable {A B D I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype D] [DecidableEq D] [Reg D]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d r t w : ℕ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000

/-- The gate scale can be up to exponential in the depth scale. -/
structure Scale (N D : ℕ) : Prop where
  gates : 0 < N
  depth : 0 < D
  size : N ≤ 2^(4*D)

variable {N H : ℕ}

theorem Scale.clog (h : Scale N H) (hw : n ≤ c*N) : Nat.clog 2 n + 1 ≤ (c+5)*H := by
  have hc : c ≤ 2^c := Nat.lt_two_pow_self.le
  have ha := Nat.mul_le_mul hc h.size
  rw [← pow_add] at ha
  have h1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (hw.trans ha)
  have h2 := Nat.le_mul_of_pos_right c h.depth
  have := h.depth
  rw [add_mul]
  omega

theorem Scale.table (u : ℕ) : Scale (2^u) (u+1) :=
  ⟨by positivity,by omega,Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem Scale.sort (h : k ≤ u) : Scale (2^k*(u+1)^3) (u+1) := by
  refine ⟨by positivity,by omega,?_⟩
  have ht := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h)
    (Nat.pow_le_pow_left (show u+1 ≤ 2^u from Nat.lt_two_pow_self) 3)
  rw [← pow_mul,← pow_add] at ht
  exact ht.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem Scale.word (u : ℕ) : Scale (u+1) (u+1) :=
  ⟨by omega,by omega,(show u+1 ≤ 2^u from Nat.lt_two_pow_self).trans
    (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- All the factors in a composite circuit are charged against the same
two scales. The last parameter is a constant independent of their sizes. -/
def Cost (N H c : ℕ) (f : A → B) : Prop := Computes f (c*N) (c*H)

namespace Cost

variable {E : Type} [Reg E] [Fintype E] [DecidableEq E] {f : A → B} {r' : B → D}
  {p' : A → D} {F : A → B × D}

omit [Fintype A] [Fintype B] in
theorem of_comp (h : Computes f g d) (hg : g ≤ c*N) (hd : d ≤ c*H) : Cost N H c f :=
  h.mono hg hd

omit [Fintype A] [Fintype B] in
theorem comp (h : Cost N H c f) : Computes f (c*N) (c*H) := h

omit [Fintype A] [Fintype B] in
theorem width_le (h : Cost N H c f) : width B ≤ c*N := h.comp.width_le

omit [Fintype A] [Fintype B] in
theorem mono (h : Cost N H c f) (hc : c ≤ b) : Cost N H b f :=
  h.comp.mono (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ hc)

omit [Fintype A] [Fintype B] in
theorem change {v : A → B} (h : Cost N H c f) (hf : ∀ x, f x = v x) : Cost N H c v :=
  h.comp.change hf

omit [Fintype A] [Fintype B] [Fintype D] in
theorem onFirst (h : Cost N H c f) (D : Type) [Reg D] [DecidableEq D] :
    Cost N H c (fun x : A × D => f x.1) := h.comp.onFirst D

omit [Fintype A] [Fintype B] [Fintype D] in
theorem onSecond (h : Cost N H c f) (D : Type) [Reg D] [DecidableEq D] :
    Cost N H c (fun x : D × A => f x.2) := h.comp.onSecond D

omit [Fintype A] [Fintype B] [Fintype D] in
theorem input {e : D ≃ A} (h : Cost N H c f) (he : Wiring e) :
    Cost N H c (fun x => f (e x)) := h.comp.input he

omit [Fintype A] [Fintype B] [Fintype D] in
theorem output {e : B ≃ D} (h : Cost N H c f) (he : Wiring e) :
    Cost N H c (fun x => e (f x)) := h.comp.output he

theorem seq (h : Cost N H c f) (k : Cost N H b r') :
    Cost N H (c+b) (fun x => r' (f x)) := by
  unfold Cost
  rw [add_mul,add_mul]
  exact h.comp.seq k.comp

theorem fork (h : Cost N H c f) (k : Cost N H b p') :
    Cost N H (c+b) (fun x => (f x,p' x)) := by
  unfold Cost
  rw [add_mul,add_mul]
  exact h.comp.fork k.comp

theorem tensor {v : D → E} (h : Cost N H c f) (k : Cost N H b v) :
    Cost N H (c+b) (fun x : A × D => (f x.1,v x.2)) := by
  unfold Cost
  rw [add_mul,add_mul]
  exact (h.comp.tensor k.comp).mono le_rfl (by omega)

theorem rows (h : Cost N H c f) (I : Type) [Fintype I] [DecidableEq I]
    (hs : Fintype.card I*N ≤ m) :
    Cost m H c (fun x : I → A => fun i => f (x i)) := by
  apply of_comp (h.comp.rows I) _ le_rfl
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left c hs

theorem pick (h : Scale N H) (p : Pick f) (hw : width B ≤ c*N) :
    Cost N H (10*(c+1)) f := by
  apply of_comp p.compute
  · rw [mul_assoc,add_mul]; omega
  · have := h.depth
    rw [mul_assoc,add_mul]; omega

theorem copy (h : Scale N H) (hw : width A ≤ c*N) :
    Cost N H (10*(c+1)) (fun x : A => x) := by
  apply of_comp (Computes.copy A)
  · rw [mul_assoc,add_mul]; omega
  · have := h.depth
    rw [mul_assoc,add_mul]; omega

omit [Fintype A] [Fintype B] in
theorem const (h : Scale N H) (A : Type) [Reg A] [DecidableEq A] (y : B) (hw : width B ≤ c*N) :
    Cost N H (10*(c+1)) (fun _ : A => y) := by
  apply of_comp (Computes.const A y)
  · rw [mul_assoc,add_mul]; omega
  · have := h.depth
    rw [mul_assoc,add_mul]; omega

omit [Fintype A] [Fintype B] in
theorem single (h : Scale N H) (hk : Computes f b b) : Cost N H b f :=
  hk.mono (Nat.le_mul_of_pos_right _ h.gates) (Nat.le_mul_of_pos_right _ h.depth)

theorem fst (h : Cost N H c F) (s : Scale N H) :
    Cost N H (c+10*(c+1)) (fun x => (F x).1) := by
  have hw := h.width_le
  rw [width_prod] at hw
  exact h.seq (pick s (Pick.fst _ _) ((Nat.le_add_right _ _).trans hw))

theorem snd (h : Cost N H c F) (s : Scale N H) :
    Cost N H (c+10*(c+1)) (fun x => (F x).2) := by
  have hw := h.width_le
  rw [width_prod] at hw
  exact h.seq (pick s (Pick.snd _ _) ((Nat.le_add_left _ _).trans hw))

theorem eq (s : Scale N H) (ht : Tester t) (hw : width A ≤ c*N) :
    Cost N H ((t+70)*(c+5)) (fun z : A × A => decide (z.1 = z.2)) := by
  have hc := (unequal_cost ht A).seq negate
  apply (Cost.of_comp hc ?_ ?_).change
  · intro z; simp [eq_comm]
  · have := s.gates
    have hu := Nat.mul_le_mul_left t hw
    have hn := Nat.le_mul_of_pos_right t s.gates
    ring_nf at hu hn ⊢
    omega
  · have hu := s.clog hw
    have hm := Nat.mul_le_mul_left t hu
    have hp := s.depth
    ring_nf at hu hm ⊢
    omega

end Cost

end HexagonV2.Lookup
