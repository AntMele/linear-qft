import UnitaryQFT.Fast.Convolution

/-! Transform, multiply pointwise, transform again, and divide
by the transform length by a rotation modulo 2^k+1. Each of the
pointwise products will be computed by a recursive call. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}

open Residue

abbrev Multiplier := ℕ → ℕ → Charged ℕ

def Valid (m : Multiplier) (k : ℕ) :=
  ∀ x ≤ 2^k, ∀ y ≤ 2^k, (m x y).out = x*y

def Budget (m : Multiplier) (c : ℕ) := ∀ x y, (m x y).cost ≤ c

def pointwise (m : Multiplier) (k N : ℕ) (u v : Words) : Charged Words :=
  let w := Vector.ofFn (n := N) (fun i => m (u i) (v i))
  let call (i : ℕ) := if hi : i < N then w[i]'hi else ⟨0,0⟩
  ⟨store N (fun i => reduce k (call i).out),
    (∑ i ∈ range N, (call i).cost) + N*scan k⟩

theorem pointwise_budget {m : Multiplier} {c : ℕ} (hm : Budget m c)
    (k N : ℕ) (u v : Words) :
    (pointwise m k N u v).cost ≤ N*c + N*scan k := by
  unfold pointwise
  dsimp only
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ _ ∈ range N, c := by
      refine sum_le_sum fun i hi => ?_
      simpa [mem_range.mp hi] using hm (u i) (v i)
    _ = _ := by simp

theorem pointwise_correct {m : Multiplier} (hm : Valid m k)
    {u v : Words} {x y : Signal k} (hu : Represents k n u x) (hv : Represents k n v y) :
    Represents k n (pointwise m k n u v).out (fun i => x i*y i) := by
  unfold pointwise
  dsimp only
  apply stored
  intro i hi
  obtain ⟨ux,ue⟩ := hu i hi
  obtain ⟨vx,ve⟩ := hv i hi
  simp [hi,hm _ ux _ vx,←ue,←ve,←Nat.cast_mul]
  exact reduce_correct (Nat.mul_le_mul ux vx)

def unscale (k n : ℕ) (x : Words) (i : ℕ) :=
  slide k (x ((2^n-i)%2^n)) (2*k-n)

theorem unscale_correct (h : 2^(n+1)*d = 2*k) (hn : n+1 ≤ 2*k)
    {x : Words} {f g : Words}
    (hx : Represents k (2^(n+1)) x (DFT k (n+1) d (spectrum k n d f g)))
    {i : ℕ} (hi : i < 2^(n+1)) :
    Holds k (unscale k (n+1) x i) (conv (2^n) f g i) := by
  have he := hx ((2^(n+1)-i)%2^(n+1)) (Nat.mod_lt _ (by positivity))
  rw [inverse_product h _ _ hi] at he
  have ht := slide_correct he (Nat.sub_le (2*k) (n+1))
  have hz : ((2^(n+1):ℕ):R k) * (2:R k)^(2*k-(n+1)) = 1 := by
    push_cast
    rw [←pow_add,Nat.add_sub_of_le hn,period]
  rw [mul_right_comm,hz,one_mul] at ht
  exact ht

def run (m : Multiplier) (k n d : ℕ) (f g : Words) : Charged Words :=
  let N := 2^(n+1)
  let u := fft k (n+1) d (store N (pad (2^n) f))
  let v := fft k (n+1) d (store N (pad (2^n) g))
  let w := pointwise m k N u.out v.out
  let z := fft k (n+1) d w.out
  ⟨store N (unscale k (n+1) z.out),
    u.cost + v.cost + w.cost + z.cost + N*(3*scan k)⟩

theorem run_budget {m : Multiplier} {c : ℕ} (hm : Budget m c)
    (k n d : ℕ) (f g : Words) :
    (run m k n d f g).cost ≤ 2^(n+1)*(c+(6*n+13)*scan k) := by
  simp only [run,fft_cost]
  refine (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_left (pointwise_budget hm ..) _) _) _).trans_eq ?_
  ring

theorem run_correct {m : Multiplier} (hm : Valid m k)
    (h : 2^(n+1)*d = 2*k) (hn : n+1 ≤ 2*k) {f g : Words}
    (hf : ∀ i < 2^n, f i ≤ 2^k) (hg : ∀ i < 2^n, g i ≤ 2^k) :
    Represents k (2^(n+1)) (run m k n d f g).out (fun i => conv (2^n) f g i) := by
  have he (v : Words) (hv : ∀ i < 2^n, v i ≤ 2^k) :
      Represents k (2^(n+1)) (store (2^(n+1)) (pad (2^n) v)) (embed k (2^n) v) := by
    apply stored
    intro i _
    refine ⟨?_,rfl⟩
    unfold pad
    split
    · exact hv _ (by assumption)
    · exact Nat.zero_le _
  have hx := fft_correct h (pointwise_correct hm (fft_correct h (he f hf)) (fft_correct h (he g hg)))
  unfold run
  apply stored
  exact fun _ hi => unscale_correct (f:=f) (g:=g) h hn hx hi

end UnitaryQFT.Preprocessing.Fast
