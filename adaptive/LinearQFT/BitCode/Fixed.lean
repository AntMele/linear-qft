import LinearQFT.BitCode.Canonical

/-! Write a fixed-width field from least to most significant bit. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Block
variable {A B C D : Type} {s u v : Tapes} {n m : ℕ}

variable [Finite A]

def writeBits (t : Port) : ℕ → (A → ℕ) → Block A A
  | 0,_ => jump id
  | n+1,f => (put t (fun a => low (f a)) id).seq
    (writeBits t n (fun a => f a/2))

theorem write_bits {t : Port} (ht : t ≠ .workB) (n : ℕ) (f : A → ℕ)
    (a : A) (hs : s .workB = []) :
    (writeBits t n f).Runs a s a
      (Function.update s t ((pad n (f a)).reverse ++ s t)) (n+1) := by
  induction n generalizing f s with
  | zero =>
    simp only [writeBits,pad,List.reverse_nil,List.nil_append,Function.update_eq_self]
    exact branch id a hs
  | succ n ih =>
    let s' := Function.update s t (low (f a) :: s t)
    have h : s' .workB = [] := by simp [s',Ne.symm ht,hs]
    have he := (write t (fun i => low (f i)) id a s).seq (ih (fun i => f i/2) h)
    simpa [writeBits,s',pad,Function.update_idem,add_comm 1] using he

def addZeros (t : Port) (n : ℕ) := writeBits (A := A) t n (fun _ => 0)

theorem prepend {t : Port} (ht : t ≠ .workB) (n : ℕ) (a : A) (hs : s .workB = []) :
    (addZeros t n).Runs a s a (Function.update s t (zeros n ++ s t)) (n+1) := by
  have he : pad n 0 = zeros n := pad_eq _ _ _ (zeros_len _) (val_zeros _)
  simpa only [addZeros,he,zeros,List.reverse_replicate] using
    write_bits ht n (fun _ => 0) a hs

def discard (t : Port) : ℕ → Block A A
  | 0 => jump id
  | n+1 => (pop t (fun a _ => a)).seq (discard t n)

theorem discard_run {t : Port} (ht : t ≠ .workB) (n : ℕ) (a : A) (hs : s .workB = []) :
    (discard t n).Runs a s a (Function.update s t ((s t).drop n)) (n+1) := by
  induction n generalizing s with
  | zero => simpa [discard] using branch id a hs
  | succ n ih =>
    let s' := Function.update s t (s t).tail
    have h : s' .workB = [] := by simp [s',Ne.symm ht,hs]
    have he := (fetch t (fun i _ => i) a s).seq (ih h)
    simpa [discard,s',Function.update_idem,← List.drop_one,List.drop_drop,add_comm 1] using he

end Block

end LinearQFT.BitCode
