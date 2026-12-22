import UnitaryQFT.Encoder.Ports

/-! One level of the recursion prints a compressor, the shorter encoder and another call to the same compressor. The output begins with an unaltered copy of the input. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open LinearQFT.Expanders LinearQFT.BitMachine Batch

namespace Encoder

variable {m n j : ℕ}

def embed (h : j ≤ n) : Fin j ↪ Fin n := Fin.castLEEmb h

def level (n j m : ℕ) := (Index.fin n).sum ((Index.fin j).sum (Index.fin m))

def stepNet (h : j ≤ n) (a : Net (Fin m) (Fin j)) (c : Net (Fin n) (Fin m)) :
    Net (Fin n) (Fin (n+(j+m))) :=
  let v := Index.fin n
  let w := Index.fin m
  let u := Index.fin j
  let e := level n j m
  let last := (Net.inject u (embed h)).link v c
  let post := (Net.same u).split u u w last
  let sub := (c.link w a).link u post
  let full := (Net.same v).split v v (u.sum w) sub
  full.link e (Net.inject e e.name.symm.toEmbedding)

theorem step_prints (h : j ≤ n) (hn : n = 4*m) (hj : j ≤ 2*m)
    {A : Matrix (Fin j) (Fin m) ℤ} {C : Matrix (Fin m) (Fin n) ℤ}
    {a : Net (Fin m) (Fin j)} {c : Net (Fin n) (Fin m)}
    (ha : a.Prints A (4096*m)) (hc : c.Prints C (1024*n)) :
    (stepNet h a c).Prints
      (Batch.padding (level n j m).name.symm.toEmbedding * recurse A C (embed h)) (4096*n) := by
  let v := Index.fin n
  let w := Index.fin m
  let u := Index.fin j
  let e := level n j m
  have last := (Net.inject_prints u (embed h)).link hc v
  have post := (Net.same_prints u).split last u u w
  have sub := (hc.link ha w).link post u
  have full := (Net.same_prints v).split sub v v (u.sum w)
  apply (full.link (Net.inject_prints e e.name.symm.toEmbedding) e).mono
  simp only [e,v,u,w,level,Index.sum,Index.fin]
  omega

theorem step_distance (h : j ≤ n) (hn : n = 4*m) {η : ℝ} (hη : η ≤ μ)
    {A : Matrix (Fin j) (Fin m) ℤ} {C : Matrix (Fin m) (Fin n) ℤ}
    (ha : Distance η A)
    (hc : ∀ x, (wt x : ℝ) ≤ μ * n → 4 * wt x ≤ wt (C *ᵥ x)) :
    Distance η (Batch.padding (level n j m).name.symm.toEmbedding * recurse A C (embed h)) := by
  intro x hx
  rw [← mulVec_mulVec,wt_padding]
  exact recurse_distance _ hn hη ha hc x hx

end Encoder

end UnitaryQFT.Preprocessing.Wired
