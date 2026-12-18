import LinearQFT.Circuit.Delivery

/-!
Worst-branch costs of streaming consumption. The factor 150 per resource
bit is a common bound for the QFT and storage consumers. The same allocation
is reused for every round. The extra charge in the zero-round case discards
the checks.
-/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Slot Resource

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {p h P : ℕ}

def peak (m p : ℕ) := 3*m*p+3*p
def stepGates (w d m p : ℕ) := (roundFactor w d+75)*m*p
def costFactor (w d : ℕ) := 2*(roundFactor w d+75)
def factoryGates (w d Q m p : ℕ) := costFactor w d * ((Q+m)*p) + 6*m*p^2
def randomBits (Q m p : ℕ) := (2*Q+m)*(2*p)

theorem stream_program (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (C : Code h) (w B : ℕ)
    {l : List (Slot p A)} (hl : AllFit P l) :
    Program P (stream C w B l) (B*stepGates w C.d (4*h) p + (4*h)*p)
      (width A+peak (4*h) p) (B*((4*h)*(2*p))) := by
  induction B generalizing l with
  | zero =>
    rw [stream, zero_mul, zero_mul, zero_add]
    refine (Program.discard _ _).mono ?_ ?_ le_rfl
    · rw [checks_width]; exact le_of_eq (by ring)
    · rw [checks_width]; unfold peak; nlinarith
  | succ B ih =>
    rw [stream]
    refine ((step_program h3 hp h1 C w (hl.take _)).seq (ih (hl.drop _))).mono
      (le_of_eq ?_) ?_ (le_of_eq ?_)
    · unfold stepGates; ring
    · unfold peak; omega
    · ring

theorem init_bound (h p : ℕ) (hp : 0 < p) :
    (2*h)*((5*p+4)*p) + (4*h)*p ≤ 6*(4*h)*p^2 := by
  have he : p ≤ p^2 := by nlinarith
  nlinarith [Nat.mul_le_mul_left h he]

theorem steps_bound (w d B Q m p : ℕ) (hb : B*m ≤ 2*Q+m) :
    B*stepGates w d m p ≤ costFactor w d*((Q+m)*p) := by
  calc
    _ = (roundFactor w d+75)*((B*m)*p) := by unfold stepGates; ring
    _ ≤ (roundFactor w d+75)*((2*(Q+m))*p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by unfold costFactor; ring

theorem run_program (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p) (C : Code h) (w B : ℕ)
    {l : List (Slot p A)} (hl : AllFit P l) (hb : B*(4*h) ≤ 2*l.length+4*h) :
    Program P (run C w B l) (factoryGates w C.d l.length (4*h) p)
      (width A+peak (4*h) p) (randomBits l.length (4*h) p) := by
  refine ((init_program hp h).seq (stream_program h3 hp h1 C w B hl)).mono ?_ ?_ ?_
  · unfold factoryGates
    have := steps_bound w C.d B l.length _ p hb
    have := init_bound h p h1
    omega
  · apply max_le _ le_rfl
    unfold peak
    nlinarith
  · unfold randomBits
    rw [zero_add, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hb

theorem ideal_program (hp : p+1 ≤ P) {l : List (Slot p A)} (hl : AllFit P l) :
    Program P (ideal l) (l.length*((5*p+154)*p)) (width A+5*p) 0 := by
  induction l with
  | nil =>
    rw [ideal,List.length_nil,zero_mul]
    exact (Program.coherent Gates.skip).mono le_rfl (by omega) le_rfl
  | cons s t ih =>
    have head : Program P (s.supplied (choi p)) ((5*p+154)*p) (width A+5*p) 0 := by
      have hs := hl s (List.mem_cons_self ..)
      have hc := (Program.append (A := A) (choi_cost hp)).pre hs
      exact hc.mono (by rw [pair_width]; exact le_of_eq (by ring)) (by rw [pair_width]; omega)
        le_rfl
    rw [ideal,List.length_cons,Nat.succ_mul]
    exact (head.seq (ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu)))).mono
      (by omega) (by omega) le_rfl

theorem execute_program (S : Setup) (ε : ℝ) (h3 : 3 ≤ P) (hp : p+1 ≤ P) (h1 : 0 < p)
    {l : List (Slot p A)} (hl : AllFit P l) :
    Program P (S.execute ε l)
      (factoryGates S.band S.family.d l.length (S.batch p l.length ε) p)
      (width A+peak (S.batch p l.length ε) p)
      (randomBits l.length (S.batch p l.length ε) p) := by
  unfold Setup.execute
  split
  · next hsmall =>
    refine (ideal_program hp hl).mono ?_ ?_ (Nat.zero_le _)
    · unfold factoryGates
      refine le_trans ?_ (Nat.le_add_right _ _)
      rw [mul_left_comm]
      have he : 5*p+154 ≤ costFactor S.band S.family.d := by unfold costFactor roundFactor; omega
      gcongr
      exact Nat.le_add_right _ _
    · have hpos : 0 < S.batch p l.length ε := by
        unfold Setup.batch; exact Nat.mul_pos (by decide) (S.rows_pos _ _ _)
      unfold peak
      nlinarith
  · exact run_program h3 hp h1 (S.code _ _ _) S.band _ hl (S.produced p l.length ε)

end LinearQFT.Circuit
