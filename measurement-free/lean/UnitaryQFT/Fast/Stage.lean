import UnitaryQFT.Fast.Packing

/-! For b=2^n, a stage multiplies two integers of fewer than b²
bits. It calls a multiplier on 4b+1 bits exactly 2b times. -/
namespace UnitaryQFT.Preprocessing.Fast
open Finset
open Exact.Run

variable {a b k n t d : ℕ}


def stage (n : ℕ) (m : Multiplier) : Multiplier := fun x y =>
  let b := 2^n
  let f := unpack b n x
  let g := unpack b n y
  let v := run m (4*b) n 4 f.out g.out
  let r := pack b (n+1) v.out
  ⟨r.out,f.cost+g.cost+v.cost+r.cost⟩

theorem stage_budget {m : Multiplier} {c : ℕ} (hm : Budget m c) (n : ℕ) :
    Budget (stage n m) (2^(n+1)*(c+(8*n+16)*scan (4*2^n))) := by
  intro x y
  simp only [stage,unpack_cost,pack_cost]
  refine (Nat.add_le_add_right (Nat.add_le_add_left (run_budget hm ..) _) _).trans_eq ?_
  rw [pow_succ]
  ring

theorem run_exact {m : Multiplier} (hm : Valid m (4*2^n))
    {f g : Words} (hf : Bounded f (2^n) (2^n)) (hg : Bounded g (2^n) (2^n)) :
    sumAt (2^n) (2^(n+1)) (run m (4*2^n) n 4 f g).out =
      sumAt (2^n) (2^n) f * sumAt (2^n) (2^n) g := by
  have hn := Nat.lt_two_pow_self (n:=n)
  have he : 2^(n+1)*4 = 2*(4*2^n) := by rw [pow_succ]; ring
  have hw : 2^(2^n) ≤ 2^(4*2^n) := Nat.pow_le_pow_right (by decide) (by omega)
  have hx := run_correct hm he (by omega) (f:=f) (g:=g)
    (fun i hi => (hf i hi).trans hw) (fun i hi => (hg i hi).trans hw)
  rw [←conv_product,←pow_succ']
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [Residue.unique (hx i hi') ⟨conv_bound hf hg hn.le i,rfl⟩]

theorem stage_valid {m : Multiplier} (hm : Valid m (4*2^n)) {r : ℕ}
    (hr : r < 2^n*2^n) : Valid (stage n m) r := by
  intro x hx y hy
  have hl := Nat.pow_lt_pow_right (by decide : 1 < 2) hr
  obtain ⟨tx,hf⟩ := unpack_correct (hx.trans_lt hl)
  obtain ⟨ty,hg⟩ := unpack_correct (hy.trans_lt hl)
  simp only [stage,pack_correct]
  exact (run_exact hm hf hg).trans (congrArg₂ Nat.mul tx ty)

end UnitaryQFT.Preprocessing.Fast
