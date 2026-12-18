import LinearQFT.Scaling.Length
import LinearQFT.Fourier.Digits

/-!
Interface for an imported strongly explicit graph construction.

A machine has a fixed finite instruction table, six input/output stacks
and two scratch stacks. Reading or writing one bit takes one step.
The machine cannot evaluate arbitrary functions of a vertex name in one
step. A time certificate is a bound on the number of these transitions.
-/

namespace LinearQFT.BitMachine

inductive Port
  | index | size | vertex | edge | first | second | workA | workB
deriving DecidableEq, Fintype

abbrev Tapes := Port → List Bool

def encode (x : ℕ) := List.ofFn fun i : Fin (bits x) => x.testBit i.val

def unpack (w : List Bool) :=
  ∑ i : Fin w.length, 2^i.val * if w[i.val] then 1 else 0

@[simp] theorem encode_length (x : ℕ) : (encode x).length = bits x := by simp only [encode,List.length_ofFn]

theorem unpack_encode (x : ℕ) : unpack (encode x) = x := by
  calc
    _ = ∑ i : Fin (encode x).length, 2^i.val * digit x i.val := by
      unfold unpack
      apply Finset.sum_congr rfl
      intro i _
      simp only [encode,digit_if,List.getElem_ofFn]
    _ = x := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2^i * digit x i), binary_prefix,encode_length]
      exact Nat.mod_eq_of_lt (bits_fit _)

def arguments (i h v e : ℕ) : Tapes
  | .index => encode i
  | .size => encode h
  | .vertex => encode v
  | .edge => encode e
  | _ => []

inductive Instr (q : ℕ)
  | stop
  | push (t : Port) (b : Bool) (next : Fin q)
  | read (t : Port) (empty zero one : Fin q)

structure Machine where
  states : ℕ
  start : Fin states
  code : Fin states → Instr states

namespace Machine
variable (M : Machine)
abbrev State := Fin M.states × Tapes

def step (s : M.State) : M.State :=
  match M.code s.1 with
  | .stop => s
  | .push t b k => (k,Function.update s.2 t (b :: s.2 t))
  | .read t e u v =>
    match s.2 t with
    | [] => (e,s.2)
    | b :: w => (if b then v else u, Function.update s.2 t w)

def run (n : ℕ) (a : Tapes) := M.step^[n] (M.start,a)

def Halt (n : ℕ) (a : Tapes) := M.code (M.run n a).1 = Instr.stop

def Returns (a : Tapes) (x y time : ℕ) : Prop :=
  ∃ k, k ≤ time ∧ M.Halt k a ∧
    (M.run k a).2 .first = encode x ∧ (M.run k a).2 .second = encode y

theorem sticky (a : Tapes) {k n : ℕ} (hh : M.Halt k a) (hle : k ≤ n) :
    M.run n a = M.run k a := by
  induction n, hle using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    have he : M.run (n+1) a = M.step (M.run n a) := Function.iterate_succ_apply' _ _ _
    rw [he,ih,step,hh]

def readResult (a : Tapes) (t : ℕ) :=
  (unpack ((M.run t a).2 .first), unpack ((M.run t a).2 .second))

theorem result {a : Tapes} {x y t n : ℕ} (h : M.Returns a x y t) (ht : t ≤ n) :
    M.readResult a n = (x,y) := by
  obtain ⟨k,hk,hstop,hx,hy⟩ := h
  rw [readResult,M.sticky a hstop (hk.trans ht),hx,hy,unpack_encode,unpack_encode]

theorem deterministic {a : Tapes} {x y x' y' t t' : ℕ}
    (h : M.Returns a x y t) (h' : M.Returns a x' y' t') : (x,y) = (x',y') :=
  (M.result h (le_max_left t t')).symm.trans (M.result h' (le_max_right t t'))

end Machine
end LinearQFT.BitMachine
