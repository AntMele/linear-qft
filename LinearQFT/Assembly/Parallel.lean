import LinearQFT.Assembly.Gradient
import LinearQFT.Circuit.Parallel

/-! Running the same addressed construction on a list of disjoint
registers. Each invocation may reuse the same scratch space. -/

noncomputable section
namespace LinearQFT.Assembly
open Matrix Circuit

variable {A B I : Type} [Reg A] [Reg B] {S : Set Wire} {m p P g : ℕ}

theorem View.cons (x : Fin (m+1) → Frame A) :
    View (Fin.consEquiv (fun _ : Fin (m+1) => A)).symm (array x)
      (pair (x 0) (array (fun i : Fin m => x i.succ))) := by
  rintro (j|⟨i,j⟩)
  · exact ⟨(0,j),rfl,fun _ => rfl⟩
  · exact ⟨(i.succ,j),rfl,fun _ => rfl⟩

theorem View.bits (x : Span) (p : ℕ) :
    View (bitsEquiv p) (word x p) (array fun i : Fin p => one (x.get i)) := by
  rintro ⟨i,j⟩
  exact ⟨i,rfl,fun _ => rfl⟩

theorem View.arrayAt [Fintype I] [DecidableEq I] {e : A ≃ B}
    {x : I → Frame A} {y : I → Frame B} (h : ∀ i, View e (x i) (y i)) :
    View (Equiv.piCongrRight (fun _ : I => e)) (array x) (array y) := by
  rintro ⟨i,j⟩
  obtain ⟨k,hk,hv⟩ := h i j
  exact ⟨(i,k),hk,fun a => hv (a i)⟩

theorem Budget.parallel {f : Fin m → Tape} (h : ∀ i, Budget P g (f i)) :
    Budget P (m*g) ((List.finRange m).flatMap f) := by
  simpa only [List.length_finRange] using loop (l := List.finRange m) (fun i _ => h i)

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem Emit.parallel {x : Fin m → Frame A} {t : Fin m → Tape}
    (U : Fin m → Sq A) (h : ∀ i, Emit S (x i) (U i) (t i)) :
    Emit S (array x) (LinearQFT.parallel U) ((List.finRange m).flatMap t) := by
  induction m with
  | zero =>
    have he : U = (fun _ => 1) := funext (fun i => Fin.elim0 i)
    rw [he,parallel_one]; exact .skip
  | succ m ih =>
    let V := fun i : Fin m => U i.succ
    have hc := (((h 0).left (array fun i : Fin m => x i.succ)).seq
      ((ih (x := fun i => x i.succ) (t := fun i => t i.succ) V
        (fun i => h i.succ)).right (x 0))).view (View.cons x)
    rw [List.finRange_succ,List.flatMap_cons,List.flatMap_map]
    apply hc.change
    ext a b
    change (onRight A (LinearQFT.parallel V) * onLeft (U 0) (Fin m → A))
      (a 0, fun i => a i.succ) (b 0, fun i => b i.succ) = ∏ i, U i (a i) (b i)
    rw [separate_entry, Fin.prod_univ_succ]
    rfl

def Prepare (S : Set Wire) (x : Frame A) (v : Ket A) (t : Tape) : Prop :=
  ∃ U : Sq A, Emit S x U t ∧ U *ᵥ basis (zeros A) = v

namespace Prepare
variable {x : Frame A} {y : Frame B} {t u : Tape} {v : Ket A} {w : Ket B}

theorem next (h : Prepare S x v t) {V : Sq A} (hv : Emit S x V u) :
    Prepare S x (V *ᵥ v) (t ++ u) := by
  obtain ⟨U,hu,rfl⟩ := h
  exact ⟨_,hu.seq hv,(mulVec_mulVec _ _ _).symm⟩

theorem both (h : Prepare S x v t) (hw : Prepare S y w u) :
    Prepare S (pair x y) (pairKet v w) (t ++ u) := by
  obtain ⟨U,hu,hx⟩ := h
  obtain ⟨V,hv,hy⟩ := hw
  refine ⟨_,(hu.left y).seq (hv.right x),?_⟩
  rw [zeros_prod, basis_pair, ← mulVec_mulVec, left_product, right_product, hx, hy]

theorem parallel {x : Fin m → Frame A} {t : Fin m → Tape}
    (v : Fin m → Ket A) (h : ∀ i, Prepare S (x i) (v i) (t i)) :
    Prepare S (array x) (bundle v) ((List.finRange m).flatMap t) := by
  choose U hu he using h
  refine ⟨_,Emit.parallel U hu,?_⟩
  rw [zeros_array, basis_array, parallel_vec]
  simp only [he]

end Prepare

def spread (x : Span) (p : ℕ) : Tape :=
  (List.finRange p).flatMap fun i : Fin p => [.H (x.get i)]

theorem spread_correct (x : Span) (p : ℕ) :
    Prepare S (word x p) (plus p) (spread x p) := by
  have hh := Emit.parallel (S := S) (x := fun i : Fin p => one (x.get i))
    (t := fun i => [.H (x.get i)]) (fun _ => hadamard) (fun _ => Emit.H)
  refine ⟨_,hh.view (View.bits x p),?_⟩
  funext z
  rw [mul_basis, zeros_word]
  change ∏ i : Fin p, hadamard (bit z i) (bit (0 : Word p) i) = sc p
  simp [hadamard,sc_digits p]

theorem spread_budget (x : Span) (p : ℕ) : Budget P p (spread x p) := by
  have h (i : Fin p) : Budget P 1 [.H (x.get i)] := Budget.single (Nat.zero_le _)
  simpa only [Nat.mul_one] using Budget.parallel h

end LinearQFT.Assembly
