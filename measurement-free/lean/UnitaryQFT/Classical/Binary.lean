import UnitaryQFT.Classical.Gate
import UnitaryQFT.Classical.Listing

/-! A binary gate list. Every record has a two-bit tag followed by
two little-endian wire indices. The second index is zero for a
single-qubit gate. The reader needs only the physical wire count. -/
namespace UnitaryQFT.Preprocessing.Binary
variable {n : ℕ}

def put : ℕ → ℕ → List Bool → List Bool
  | 0, _, tail => tail
  | d+1, x, tail => (x % 2 == 1) :: put d (x/2) tail

def get : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, xs => some (0,xs)
  | _+1, [] => none
  | d+1, b :: xs => (get d xs).map fun (x,ys) => (2*x + b.toNat, ys)

@[simp] theorem put_size (d x : ℕ) (xs : List Bool) :
    (put d x xs).length = d + xs.length := by
  induction d generalizing x with
  | zero => simp [put]
  | succ d ih => simp only [put,List.length_cons,ih]; omega

theorem get_put {d x : ℕ} (h : x < 2^d) (xs : List Bool) :
    get d (put d x xs) = some (x,xs) := by
  induction d generalizing x with
  | zero => simp [put,get,show x = 0 by simpa using h]
  | succ d ih =>
    rw [pow_succ] at h
    rw [put,get,ih (by omega)]
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with hb|hb <;>
      simp [hb] <;> omega

def emit (g : Gate n) (tail : List Bool) : List Bool :=
  match g with
  | .H i => false :: false :: put (digits n) i (put (digits n) 0 tail)
  | .T i => false :: true :: put (digits n) i (put (digits n) 0 tail)
  | .CNOT i j _ => true :: false :: put (digits n) i (put (digits n) j tail)

def read (n : ℕ) : List Bool → Option (Gate n × List Bool)
  | b :: c :: xs => do
    let (i,ys) ← get (digits n) xs
    let (j,zs) ← get (digits n) ys
    if hi : i < n then
      if b then
        if hj : j < n then
          if he : i ≠ j then
            return (.CNOT ⟨i,hi⟩ ⟨j,hj⟩ (fun h => he (congrArg Fin.val h)),zs)
          else none
        else none
      else return ((if c then .T ⟨i,hi⟩ else .H ⟨i,hi⟩),zs)
    else none
  | _ => none

theorem read_emit (g : Gate n) (xs : List Bool) :
    read n (emit g xs) = some (g,xs) := by
  have hi (i : Fin n) : i.val < 2^digits n := by
    have hu : 2*n ≤ 2^digits n := Nat.le_pow_clog (by decide : 1 < 2) _
    omega
  have hz : 0 < 2^digits n := by positivity
  cases g with
  | H i | T i => simp [emit,read,get_put (hi i),get_put hz,i.isLt]
  | CNOT i j h =>
    have hn : i.val ≠ j.val := fun he => h (Fin.ext he)
    simp [emit,read,get_put (hi i),get_put (hi j),i.isLt,j.isLt,hn]

def write (gs : List (Gate n)) : List Bool := gs.foldr emit []

def parse (n : ℕ) : ℕ → List Bool → Option (List (Gate n))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel+1, b :: xs => do
    let (g,ys) ← read n (b :: xs)
    let gs ← parse n fuel ys
    return g :: gs

def decode (n : ℕ) (xs : List Bool) := parse n xs.length xs

theorem size (gs : List (Gate n)) :
    (write gs).length = gs.length * (2+2*digits n) := by
  induction gs with
  | nil => simp [write]
  | cons g gs ih =>
    change (emit g (write gs)).length = _
    cases g <;> simp only [emit,List.length_cons,put_size,ih,add_mul,one_mul] <;> omega

theorem parse_write (gs : List (Gate n)) {fuel : ℕ} (h : gs.length ≤ fuel) :
    parse n fuel (write gs) = some gs := by
  induction gs generalizing fuel with
  | nil => cases fuel <;> simp [parse,write]
  | cons g gs ih =>
    cases fuel with
    | zero => simp at h
    | succ k =>
      change parse n (k+1) (emit g (write gs)) = _
      have hr := read_emit g (write gs)
      have hh := ih (fuel:=k) (by simpa using h)
      cases he : emit g (write gs) with
      | nil => cases g <;> simp [emit] at he
      | cons a xs =>
        rw [he] at hr
        simp [parse,hr,hh]

@[simp] theorem decode_write (gs : List (Gate n)) :
    decode n (write gs) = some gs := by
  apply parse_write
  rw [size]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem write_injective (n : ℕ) : Function.Injective (write (n:=n)) := by
  intro gs ls h
  have he := congrArg (decode n) h
  simpa using he

/-- Count output bits for a list whose physical width and number of
instructions are both bounded by a constant times the problem size. -/
theorem output_bound {N C : ℕ} (hN : 0 < N) (hn : n ≤ C*N)
    (gs : List (Gate n)) (hg : gs.length ≤ C*N) :
    (write gs).length ≤ (C*(2+2*(C+1))) * quasi 1 N := by
  have hd := digits_scale hN hn
  have hh : 2+2*digits n ≤ (2+2*(C+1))*digits N := by
    rw [add_mul]; have := digits_pos hN
    rw [mul_assoc]; omega
  rw [size,quasi,pow_one]
  exact (Nat.mul_le_mul hg hh).trans_eq (by ring)

theorem combined_output_bound {N C m : ℕ} (hN : 0 < N) (hm : 0 < m)
    (hn : n ≤ C*(N+m)) (gs : List (Gate n)) (hg : gs.length ≤ C*(N+m)) :
    (write gs).length ≤ (C*(2+2*(C+1))*stretch 1 2) *
      (N*digits N + m*digits m) := by
  refine (output_bound (show 0 < N+m by omega) hn gs hg).trans ?_
  have h := quasi_split 1 hN hm (show N+m ≤ 1*(N+m) by omega)
  conv_rhs => rw [mul_assoc]
  apply Nat.mul_le_mul_left
  simpa only [quasi,pow_one,mul_one] using h

/-- Writing an instruction stream back to front is possible in one traversal.
A dagger of a T gate is seven forward T gates. -/
def inverse : Gate n → List (Gate n)
  | .T i => List.replicate 7 (.T i)
  | g => [g]

def backwards (gs : List (Gate n)) := gs.reverse.flatMap inverse

theorem backwards_size (gs : List (Gate n)) :
    (backwards gs).length ≤ 7 * gs.length := by
  induction gs with
  | nil => simp [backwards]
  | cons g gs ih =>
    have hh : (inverse g).length ≤ 7 := by cases g <;> simp [inverse]
    unfold backwards at *
    rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,
      List.length_append,List.length_cons,mul_add]
    omega

end UnitaryQFT.Preprocessing.Binary
