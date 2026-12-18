import LinearQFT.Memory.Correct

/-!
Comparison of the packed output array with the two error estimates used
in the physical correction circuit. A row is a vector of individual bits.
-/

namespace LinearQFT.Compact
open Decoder DecodeRAM RAM Factory Resource

variable {h d D p k : ℕ} {G : Graph (4*h) h} {g : Grid h d D}

theorem agrees_written (ht : Tables G (Grid.mem g)) (hr : G.Regular d)
    (hb : G.Bounded D) (v : Fin h → Word p) (hk : k ≤ p) :
    ∀ j : Fin p, j.val < k → ∀ i : Fin (4*h),
      ((readColumns g v k).2 j i).val = digit ((G.stream d D v k).written i) j := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj i
    have hl := (read_buffer ht hr hb v (k+1)).1 i
    have hk' : k < p := hk
    simp only [readColumns,appendColumn,dif_pos hk'] at hl ⊢
    by_cases h : j.val = k
    · have he : j = ⟨k,hk'⟩ := Fin.ext h
      rw [he,Function.update_self,hl,Graph.stream,Graph.advance]
      exact (digit_new ((G.stream_bounds d hb v k).2 i) (by split <;> decide)).symm
    · have he : j ≠ ⟨k,hk'⟩ := fun t => h (congrArg Fin.val t)
      rw [Function.update_of_ne he,ih hk'.le j (by omega) i,Graph.stream,Graph.advance]
      exact (digit_prev _ _ _ (by omega)).symm

def asWords {m : ℕ} (a : Sheet m p) : Fin m → Word p :=
  fun i => ↑(∑ k : Fin p, 2^k.val * (a k i).val)

def solvePacked (g : Grid h d D) (v : Fin h → Word p) : Fin (4*h) → Word p :=
  asWords (readColumns g v p).2

theorem solve_packed (ht : Tables G (Grid.mem g)) (hr : G.Regular d)
    (hb : G.Bounded D) (v : Fin h → Word p) :
    solvePacked g v = G.decode d D v := by
  funext i
  have he (j : Fin p) : ((readColumns g v p).2 j i).val =
      digit (G.decode d D v i).val j := by
    rw [agrees_written ht hr hb v le_rfl _ j.isLt i, Graph.decode,
      ZMod.val_natCast,Nat.mod_eq_of_lt ((G.stream_bounds d hb v p).2 i)]
  simp only [solvePacked,asWords,he,binary_word,ZMod.natCast_zmod_val]

def packed (g : Grid h d D) (o : Checks p h) : Batch p (4*h) :=
  let u := solvePacked g (fun j => (o.1 j).2 - (o.1 j).1)
  let v := solvePacked g (fun j => (o.2 j).1 - (o.2 j).2)
  fun i => (u i,v i)

/-- The packed decoder realizes the same function as the full feedback
program, including on branches where the estimates are wrong. -/
theorem packed_eq (C : Decoder.Code h) {a : Mem} (ht : Tables C.graph a)
    (o : Checks p h) : packed (grid h C.d C.D a) o = compute a C.d C.D o := by
  have H := solve_packed (p := p) (tables ht C.regular C.bounded) C.regular C.bounded
  have hv : (fun j => (o.2 j).1 - (o.2 j).2) = -recorded o.2 := by
    funext j
    simp [recorded]
  rw [packed,H,H,hv,compute_eq C ht]
  rfl

theorem recover (C : Decoder.Code h) {a : Mem} (ht : Tables C.graph a)
    {z : Fin (4*h) → Word p}
    (hs : ∀ k : Fin p, ((layer z k).card : ℝ) ≤ C.τ * (4*h : ℕ)) :
    solvePacked (grid h C.d C.D a) (C.graph.sums z) = z :=
  (solve_packed (tables ht C.regular C.bounded) C.regular C.bounded _).trans (C.recover hs)

end LinearQFT.Compact
