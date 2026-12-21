import UnitaryQFT.Product.AcceptStep
import UnitaryQFT.Product.TransferPerturb

/-! Initial uniform mask, decoder and weight cutoff. The unmeasured
syndrome register stays available for a later correlation circuit. -/
noncomputable section
namespace UnitaryQFT.Product.Accept
open LinearQFT LinearQFT.Circuit Finset Seed Matrix Mask
open Encoding hiding Bits
open scoped Classical
variable {D R : Type} [Reg D] [Fintype D] [DecidableEq D]
  [Fintype R] [DecidableEq R] {k m C g h : ℕ}
local notation "G" => Grid (2^m) (Fin k)
local notation "P" => Planes R m

theorem kernel (F : Seed.Family k C R) {x : D → G}
    (hx : Projection x) (hc : Computes F.candidate (g*k)) :
    ∃ V : Sq (D × P), Compiles V (m*((2*g+600*C+1200)*k)+3*(76*(k+C*k+k))) ∧
    ∀ z s r, V (z,s) (z,r) = signs F 0 (x z) s r := by
  obtain ⟨S,hs,⟨d⟩⟩ := reader F m
  letI : Fintype S := Fintype.ofEquiv _ (Reg.enc (A:=S)).symm
  letI : DecidableEq S := Classical.typeDecidableEq _
  obtain ⟨U,hu,h⟩ := d.descend x hx hc 0 (Nat.zero_le _)
  have hc' : Computes (fun _ : D × P => d.start) 0 :=
    .proj (Projection.const _)
  refine ⟨_,(restrict_cost hc' hu).mono (by rw [Nat.sub_zero]; have := d.size; omega),?_⟩
  intro z s r
  simpa only [fixed,d.initial,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,
    forall_const,true_and,if_true] using h z s r d.start

def planeWiring (m : ℕ) (R : Type) : Planes R m ≃ (R → Word m) :=
  ⟨decodePlanes,planes,planes_decode,decode_planes⟩

theorem masks {f : D × (R → Word m) → ℂ} (hu : Compiles (diagonal f) h) :
    Compiles (diagonal (fun z : D × P => f (z.1,decodePlanes z.2))) h := by
  have hw : Wiring (planeWiring m R).symm :=
    fun p => ⟨(p.2.1,p.1),fun _ => rfl⟩
  let e := Equiv.prodCongr (Equiv.refl D) (planeWiring m R)
  convert hu.view ((Wiring.refl D).prod hw.symm) using 1
  ext i j
  change diagonal _ i j = diagonal f (e i) (e j)
  simp only [diagonal_apply,Equiv.apply_eq_iff_eq]
  rfl

theorem reject_block (F : Seed.Family k C R)
    (hr : Fintype.card R ≤ 4*k) (hc : Computes F.candidate (g*k))
    (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L) :
    Compiles (diagonal (fun z : D × P => if weight (F.guess z.2) ≤ L then (1:ℂ) else 0))
      (2*((g+66000)*k*m)+12) := by
  have hh := (reject_cost F hr hc hm L hl).pre (Projection.snd (A:=D))
  have hp : Projection (fun t : Bool => (t,false,false)) :=
    projPair (Projection.self _) (Projection.const _)
  convert flag_cost (hh.map hp) using 2
  funext z
  simp [flagValue,reject,← not_lt]

def start (D : Type) [DecidableEq D] (R : Type) [Fintype R] (m : ℕ) : Sq (D × Planes R m) :=
  onRight D (parallel (fun _ : Fin m => fourier R))

theorem start_cost : Compiles (start D R m) (m*Fintype.card R) := by
  have h := (Gates.array (fun _ : Fin m => fourier R) (fun _ => fourier_cost R)).right D
  exact (Compiles.of_gate h).mono (by omega)

omit [Fintype D] [Reg D] in
theorem start_entry (z y : D) (r : P) :
    start D R m (y,r) (z,zeros P) = if y=z then sc (Fintype.card R)^m else 0 := by
  rw [start,onRight_apply]
  simp [parallel,fourier_entry,character,charBit,zeros_array]

omit [Reg D] in
theorem start_column (f : D × (R → Word m) → ℂ) (V : Sq (D × P)) (z : D) (s : P) :
    (V * diagonal (fun y : D × P => f (y.1,decodePlanes y.2)) * start D R m)
      (z,s) (z,zeros P) =
    ∑ r : P, V (z,s) (z,r) * f (z,decodePlanes r) * sc (Fintype.card R)^m := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type, sum_eq_single z]
  · simp only [mul_diagonal,start_entry,if_true]
  · intro y _ hne; simp only [start_entry,if_neg hne,mul_zero,sum_const_zero]
  · simp


def raw (F : Seed.Family k C R) (L : ℝ) (x : G) (f : P → ℂ) (s : P) :=
  if weight (F.guess s) ≤ L then
    ∑ r : P, signs F 0 x s r * f r * sc (Fintype.card R)^m else 0

theorem raw_cost (F : Seed.Family k C R) {x : D → G}
    (hx : Projection x) (hr : Fintype.card R ≤ 4*k) (hc : Computes F.candidate (g*k))
    (hm : 0 < m) (L : ℝ) (hl : 0 ≤ L)
    {f : D × (R → Word m) → ℂ} (hu : Compiles (diagonal f) h) :
    ∃ U : Sq (D × P), Compiles U (h+(5*g+2000*C+150000)*k*m) ∧
      ∀ z s, U (z,s) (z,zeros P) = raw F L (x z) (fun r => f (z,decodePlanes r)) s := by
  obtain ⟨V,hv,he⟩ := kernel F hx hc
  have hh := (reject_block F hr hc hm L hl (D:=D)).mul
    ((hv.mul (masks hu)).mul start_cost)
  refine ⟨_,hh.mono ?_,?_⟩
  · have hk := F.positive
    nlinarith only [Nat.mul_pos hk hm,Nat.mul_le_mul_left m hr,
      Nat.le_mul_of_pos_right k hm, Nat.le_mul_of_pos_right (C*k) hm,
      Nat.zero_le (g*k*m)]
  intro z s
  rw [diagonal_mul,start_column]
  simp only [he,raw]
  split <;> simp

end UnitaryQFT.Product.Accept
