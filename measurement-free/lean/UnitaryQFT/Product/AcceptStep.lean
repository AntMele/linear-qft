import UnitaryQFT.Product.AcceptGates

/-! Reverse the carries one plane at a time. At each step the mask
Hadamards come after clearing the outgoing carries and before correcting
the sign determined by the incoming carries. -/
noncomputable section
namespace UnitaryQFT.Product.Accept
open LinearQFT LinearQFT.Circuit Finset Seed Matrix Mask
open Encoding hiding Bits
variable {A S R : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg S] [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {g k m C : ℕ} {F : Seed.Family k C R}
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m
local notation "T" => (A × P) × S

def band (n : ℕ) : Finset (Fin m) := univ.filter (fun j => n ≤ j.val)

def signs (F : Seed.Family k C R) (n : ℕ) (x : G) (s r : P) :=
  ∏ j ∈ band n, sc (Fintype.card R) *
    character (F.candidate (s j)) (maskEquiv (translate F) (x,r) j)

def fixed (n : ℕ) (s r : P) := ∀ j : Fin m, j.val < n → s j = r j

omit [Fintype R] [DecidableEq R] in
theorem fixed_step (j : Fin m) (s r : P) (v : R → Bool) :
    fixed (j.val+1) (Function.update s j v) r ↔ fixed j.val s r ∧ v = r j := by
  constructor
  · intro h
    refine ⟨fun l hl => ?_,?_⟩
    · have h' := h l (by omega)
      rwa [Function.update_of_ne (show l ≠ j by omega)] at h'
    · simpa only [Function.update_self] using h j (by omega)
  · rintro ⟨h,rfl⟩ l hl
    by_cases he : l = j
    · subst l; exact Function.update_self j _ _
    · rw [Function.update_of_ne he,h l (by omega)]

theorem signs_step (j : Fin m) (x : G) (s r : P) :
    signs F j.val x s r =
      character (fun i => F.candidate (s j) (.inl i)) (Mask.carry F x r j) *
      (fourier R (s j) (r j) * signs F (j.val+1) x (Function.update s j (r j)) r) := by
  have he : band (m:=m) j.val = insert j (band (j.val+1)) := by
    ext l
    simp [band]
    omega
  unfold signs
  rw [he,prod_insert (by simp [band]),mask_linear,F.plane_sign,fourier_entry]
  let t := Function.update s j (r j)
  have ht (l : Fin m) (hl : l ∈ band (j.val+1)) : s l = t l := by
    simp only [band,mem_filter] at hl
    exact (Function.update_of_ne (by omega : l ≠ j) _ _).symm
  have hh : signs F (j.val+1) x s r = signs F (j.val+1) x t r :=
    prod_congr rfl fun l hl => by rw [ht l hl]
  unfold signs t at hh
  rw [hh]
  ring

namespace Reader
set_option Elab.async false
variable (d : Reader F m S) (x : A → Grid (2^m) (Fin k))

def advance (j : Fin m) (z : T) : S :=
  (d.step (z.2, Sum.elim (planes (x z.1.1) j) (z.1.2 j))).1

def correct (j : Fin m) (z : T) : ℂ :=
  character (fun i => F.candidate (z.1.2 j) (.inl i))
    (d.step (z.2,Sum.elim (planes (x z.1.1) j) (fun _ => false))).2

omit [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem advance_cost (hx : Projection x) (j : Fin m) :
    Computes (d.advance x j) (76*(k+C*k+k)) := by
  apply (d.cost.map Projection.fst).pre
  refine projPair Projection.snd ?_
  rintro ⟨i|i,p⟩
  · exact (hx.comp (Projection.fst.comp (Projection.fst (B:=S)))) (i,j)
  · exact .inr ⟨Sum.inl (.inr (j,i,p)),fun _ => rfl⟩

theorem correct_cost (hx : Projection x) (hc : Computes F.candidate (g*k)) (j : Fin m) :
    Compiles (diagonal (d.correct x j)) (2*(g*k+76*(k+C*k+k))+112*k+12) := by
  have he : Projection (fun z : T => z.1.2 j) :=
    fun p => .inr ⟨Sum.inl (.inr (j,p)),fun _ => rfl⟩
  have hp : Projection (fun z : T => (z.2,Sum.elim (planes (x z.1.1) j)
      (fun _ : R => false))) := by
    refine projPair Projection.snd ?_
    rintro ⟨i|i,p⟩
    · exact (hx.comp (Projection.fst.comp (Projection.fst (B:=S)))) (i,j)
    · exact .inl ⟨false,fun _ => rfl⟩
  have hl : Projection (fun y : Fin k ⊕ R → Bool => fun i : Fin k => y (.inl i)) :=
    fun p => .inr ⟨(.inl p.1,p.2),fun _ => rfl⟩
  exact character_cost (((hc.pre he).map hl).pair ((d.cost.pre hp).map Projection.snd))

def lift (j : Fin m) (V : Sq T) : Sq T := fun i l =>
  if i.2 = l.2 then V (i.1,d.advance x j i) (l.1,d.advance x j l) else 0

theorem lift_cost {V : Sq T} (hv : Compiles V g) (hx : Projection x) (j : Fin m) :
    Compiles (d.lift x j V) (g+2*(76*(k+C*k+k))+3*width S) := by
  have hh := (hv.left S).view (Wiring.swapLast (A × P) S S)
  convert restrict_cost (d.advance_cost x hx j) hh using 1
  ext i l
  exact (onLeft_apply V (i.1,d.advance x j i) (l.1,d.advance x j l) i.2 l.2).symm


open scoped Classical
def Boundary (n : ℕ) (U : Sq T) : Prop :=
  ∀ y s r a, U ((y,s),a) ((y,r),d.state (x y) r n) =
    if a = d.state (x y) r n ∧ fixed n s r then signs F n (x y) s r else 0

omit [Fintype A] [DecidableEq A] [Reg A] [Fintype S] in
theorem lift_entry (j : Fin m) {U : Sq T} (hu : d.Boundary x (j.val+1) U)
    (y : A) (s r : P) (a : S) :
    d.lift x j U ((y,s),a) ((y,r),d.state (x y) r j.val) =
      if a = d.state (x y) r j.val ∧ fixed (j.val+1) s r
      then signs F (j.val+1) (x y) s r else 0 := by
  by_cases ha : a = d.state (x y) r j.val
  · subst a
    unfold Boundary at hu
    simp only [lift,if_true,true_and,advance,d.next,hu]
    split_ifs with h h' h''
    · rfl
    · exact (h' h.2).elim
    · exfalso
      apply h
      rw [h'' j (by omega),d.next]
      exact ⟨rfl,h''⟩
    · rfl
  · simp [lift,ha]

def circuit (j : Fin m) (U : Sq T) :=
  diagonal (d.correct x j) * (gate j A S R * d.lift x j U)

omit [Reg A] in
theorem circuit_entry (j : Fin m) {U : Sq T} (hu : d.Boundary x (j.val+1) U) :
    d.Boundary x j.val (d.circuit x j U) := by
  intro y s r a
  rw [circuit,diagonal_mul,gate_mul,sum_eq_single (r j)]
  rotate_left
  · intro v _ hv
    have hn : ¬fixed (j.val+1) (Function.update s j v) r := fun h => hv ((fixed_step j s r v).mp h).2
    rw [d.lift_entry x j hu,if_neg (not_and_of_not_right _ hn),mul_zero]
  · simp
  rw [d.lift_entry x j hu]
  by_cases hh : a = d.state (x y) r j.val ∧ fixed j.val s r
  · have h' := (fixed_step j s r (r j)).mpr ⟨hh.2,rfl⟩
    rw [if_pos (And.intro hh.1 h'),if_pos hh,signs_step]
    have hzero := d.zero (x y) r j
    simp only [correct,hh.1,hzero]
  · rw [if_neg hh,if_neg (fun h => hh ⟨h.1,((fixed_step _ _ _ _).mp h.2).1⟩),mul_zero,mul_zero]

omit [Reg A] [Fintype A] [Fintype S] in
theorem skip : d.Boundary x m 1 := by
  intro y s r a
  have he : fixed m s r ↔ s = r :=
    ⟨fun h => funext (fun j => h j j.isLt),fun h _ _ => congrFun h _⟩
  have hh : band (m:=m) m = ∅ := by
    ext j
    simp [band]
  simp [one_apply,he,signs,hh,and_comm]

theorem descend (hx : Projection x) (hc : Computes F.candidate (g*k)) (n : ℕ) (hn : n ≤ m) :
    ∃ U : Sq T, Compiles U ((m-n)*((2*g+600*C+1200)*k)) ∧ d.Boundary x n U := by
  induction hn using Nat.decreasingInduction with
  | self =>
    refine ⟨1,?_,d.skip x⟩
    simpa using (Compiles.of_gate (show Gates 3 (1 : Sq T) 0 0 from Gates.skip))
  | of_succ n hn ih =>
    let j : Fin m := ⟨n,hn⟩
    obtain ⟨U,hu,h⟩ := ih
    refine ⟨_,?_,d.circuit_entry x j h⟩
    apply ((d.correct_cost x hx hc j).mul ((gate_cost j).mul (d.lift_cost x hu hx j))).mono
    rw [show m-n=m-(n+1)+1 by omega,Nat.succ_mul]
    have hs := d.size
    have hr := F.size
    have hk := F.positive
    ring_nf at hs hr ⊢
    omega

end Reader
end UnitaryQFT.Product.Accept
