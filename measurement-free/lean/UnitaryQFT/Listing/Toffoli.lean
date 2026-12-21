import UnitaryQFT.Listing.Phase

/-! Exact control of CNOT and T. A controlled T computes the conjunction
into one clean bit and uncomputes it after applying the phase. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
namespace Control
variable {n : ℕ} {a b c : Fin n} {l : List (Gate n)}


def toff (a b c : Fin n) (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :=
  [Gate.H c] ++ ccz a b c h i j ++ [.H c]

theorem half : sc 1 ^ 2 = 1/2 := by norm_num [sc_sq]

theorem toff_run (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (l : List (Gate n)) (x y : State n) :
    run (toff a b c h i j ++ l) x y =
      run l x (Function.update y c (y c ^^ (y a && y b))) := by
  simp only [toff,List.append_assoc,List.cons_append,List.nil_append,Seed.had_step,ccz_run,
    Function.update_self,Function.update_of_ne i,Function.update_of_ne j,Function.update_idem]
  cases y a && y b <;> cases y c <;> simp <;> ring_nf <;> rw [half] <;> ring

def ct (a b c : Fin n) (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :=
  toff a b c h i j ++ powT c 1 ++ toff a b c h i j

theorem ct_run (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) (l : List (Gate n)) (x y : State n)
    (hy : y c = false) :
    run (ct a b c h i j ++ l) x y = run l x y * χ (code 1 (y a && y b)) := by
  simp only [ct,List.append_assoc,toff_run,power,Function.update_self,Function.update_of_ne i,
    Function.update_of_ne j,Function.update_idem]
  have hc : Function.update y c false = y := by rw [←hy,Function.update_eq_self]
  simp [hy,hc]

theorem toff_size (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :
    (toff a b c h i j).length = 37 := rfl

theorem ct_size (h : a ≠ b) (i : a ≠ c) (j : b ≠ c) :
    (ct a b c h i j).length = 75 := rfl

end Control
end UnitaryQFT.Preprocessing.Listing
