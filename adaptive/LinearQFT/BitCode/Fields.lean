import LinearQFT.BitCode.Fixed

/-! Read a constant number of bits into the finite control, with implicit zero padding. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Block
variable {A B C D : Type} {s u v : Tapes} {n m : ℕ}

def attach {n : ℕ} (b : Bool) (x : Fin (2^n)) : Fin (2^(n+1)) :=
  ⟨b.toNat + 2*x.val,by have := x.isLt; rw [pow_succ]; cases b <;> simp <;> omega⟩

def takeBits (t : Port) : (n : ℕ) → (A : Type) → [Finite A] → Block A (A × Fin (2^n))
  | 0,A,_ => jump fun a : A => (a,⟨0,by norm_num⟩)
  | n+1,A,_ =>
    (pop t (fun (a : A) b => (a,b.getD false))).seq
      ((takeBits t n (A × Bool)).adapt id
        (fun z => (z.1.1,attach z.1.2 z.2)))

theorem mod_split (v n : ℕ) :
    (low v).toNat + 2*(v/2 % 2^n) = v % 2^(n+1) := by
  let r := v/2 % 2^n
  have hr : r < 2^n := Nat.mod_lt _ (by positivity)
  have he : v = (low v).toNat + 2*r + 2^(n+1)*(v/2/2^n) := by
    rw [pow_succ,show (low v).toNat + 2*r + 2^n*2*(v/2/2^n) =
      (low v).toNat + 2*(r + 2^n*(v/2/2^n)) by ring]
    unfold r
    rw [Nat.mod_add_div,low_div]
  have hl : (low v).toNat + 2*r < 2^(n+1) := by
    rw [pow_succ]
    have := Bool.toNat_le (low v)
    omega
  conv => rhs; rw [he]
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl]

theorem take_run [Finite A] {t : Port} (ht : t ≠ .workB) (n : ℕ) (a : A)
    (hs : s .workB = []) :
    (takeBits t n A).Runs a s (a,⟨val (s t) % 2^n, Nat.mod_lt _ (by positivity)⟩)
      (Function.update s t ((s t).drop n)) (n+1) := by
  induction n generalizing A s with
  | zero =>
    simp only [takeBits,pow_zero,Nat.mod_one,List.drop_zero,Function.update_eq_self]
    exact branch _ _ hs
  | succ n ih =>
    let s' := Function.update s t (s t).tail
    let x := (a,front (s t))
    have h : s' .workB = [] := by simp [s',Ne.symm ht,hs]
    have he := (fetch t (fun (a : A) b => (a,b.getD false)) a s).seq
      ((ih x h).adapt id (fun z => (z.1.1,attach z.1.2 z.2)) x rfl)
    rw [takeBits,show n+1+1=1+(n+1) by omega]
    apply he.change
    · refine Prod.ext rfl (Fin.ext ?_)
      change (front (s t)).toNat + 2*(val (s' t) % 2^n) = _
      rw [show s' t = (s t).tail by simp [s'],val_tail,← val_front,mod_split]
    · simp [s',Function.update_idem,← List.drop_one,List.drop_drop,add_comm 1]

end Block

end LinearQFT.BitCode
