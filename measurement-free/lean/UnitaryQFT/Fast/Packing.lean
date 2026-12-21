import UnitaryQFT.Fast.Radix

/-! Splitting and joining long bit strings by halves avoids
reading a full input for every small digit. Each level reads and
writes a linear number of bits in total. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}


def unpack (b : ℕ) : ℕ → ℕ → Charged Words
  | 0,x => ⟨store 1 (fun _ => x),scan (4*b)⟩
  | n+1,x =>
    let w := b*2^n
    let l := unpack b n (x &&& (2^w-1))
    let h := unpack b n (x >>> w)
    ⟨store (2^(n+1)) (append (2^n) l.out h.out),
      l.cost + h.cost + 2^(n+1)*scan (4*b)⟩

def pack (b : ℕ) : ℕ → Words → Charged ℕ
  | 0,f => ⟨f 0,scan (4*b)⟩
  | n+1,f =>
    let l := pack b n (store (2^n) f)
    let h := pack b n (store (2^n) (segment f (2^n)))
    ⟨l.out + (h.out <<< (b*2^n)), l.cost + h.cost + 2^(n+1)*scan (4*b)⟩

theorem unpack_cost (b n x : ℕ) :
    (unpack b n x).cost = 2^n*(n+1)*scan (4*b) := by
  induction n generalizing x with
  | zero => simp [unpack]
  | succ n ih => simp only [unpack,ih,pow_succ]; ring

theorem pack_cost (b n : ℕ) (f : Words) :
    (pack b n f).cost = 2^n*(n+1)*scan (4*b) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack,ih,pow_succ]; ring

theorem store_sum (m b : ℕ) (f : Words) : sumAt b m (store m f) = sumAt b m f := by
  exact sum_congr rfl fun _ hi => by rw [read _ (mem_range.mp hi)]

theorem pack_correct (b n : ℕ) (f : Words) :
    (pack b n f).out = sumAt b (2^n) f := by
  induction n generalizing f with
  | zero => simp [pack,sumAt]
  | succ n ih =>
    simp only [pack,ih,store_sum,pow_succ' _ n,split,Nat.shiftLeft_eq]

theorem unpack_correct {x : ℕ} (h : x < 2^(b*2^n)) :
    sumAt b (2^n) (unpack b n x).out = x ∧ Bounded (unpack b n x).out (2^n) b := by
  induction n generalizing x with
  | zero =>
    simp [sumAt,unpack,Bounded,atIndex,store] at *
    exact h.le
  | succ n ih =>
    let W := 2^(b*2^n)
    have hx : x < W*W := by
      rw [pow_succ',two_mul,mul_add,pow_add] at h
      exact h
    obtain ⟨hl,hl'⟩ := ih (x:=x%W) (Nat.mod_lt _ (by unfold W; positivity))
    obtain ⟨hr,hr'⟩ := ih (x:=x/W) (Nat.div_lt_of_lt_mul hx)
    simp only [unpack,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,store_sum]
    constructor
    · rw [pow_succ',append_sum,hl,hr,mul_comm (x/W)]
      exact Nat.mod_add_div x W
    · intro i hi
      rw [read _ hi]
      rw [pow_succ'] at hi
      unfold append
      split
      · exact hl' _ (by assumption)
      · exact hr' _ (by omega)

end UnitaryQFT.Preprocessing.Fast
