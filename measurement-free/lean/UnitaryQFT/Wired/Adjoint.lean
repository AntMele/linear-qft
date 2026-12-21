import UnitaryQFT.Wired.Place

/-! Taking the adjoint reverses the printed list, with seven T gates for each inverse T. An explicit order on the input wires also identifies a register with a word. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A : Type} [Reg A] {n a g : ℕ} {c : Circuit A} {U : Sq A}

def adj (c : Circuit A) : Circuit A :=
  ⟨c.aux,fun p => Binary.backwards (c.emit p)⟩

theorem Has.adj (h : Has c U) : Has (Wired.adj c) Uᴴ := by
  constructor
  · intro n p x hx i j
    simp only [Wired.adj,Binary.backwards_correct,conjTranspose_apply,h.entry _ _ hx]
  · intro n p
    simp only [Wired.adj,Binary.backwards_correct]
    intro x y he k hk
    rw [conjTranspose_apply] at he
    exact (h.keeps p y x (fun t => he (by rw [t,star_zero])) k hk).symm

theorem Size.adj (h : Size c g) : Size (Wired.adj c) (7*g) := by
  refine ⟨h.space.trans (by omega),fun p => ?_⟩
  exact (Binary.backwards_size _).trans (Nat.mul_le_mul_left 7 (h.length p))

noncomputable def word (e : Pos A ≃ Fin n) : A ≃ Word n :=
  Reg.enc.trans ((Equiv.arrowCongr e (Equiv.refl Bool)).trans (bitsEquiv n).symm)

theorem word_read (e : Pos A ≃ Fin n) (x : A) (i : Fin n) :
    bit (word e x) i.val = atBit x (e.symm i) := by
  rw [←bitsEquiv_apply,word,Equiv.trans_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  rfl

theorem encode (e : Pos A ≃ Fin n) (x : A) (a : ℕ) :
    config e a x = line a (word e x) := by
  funext k
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective k
  cases i with
  | inl i =>
    simp [config,line,i.isLt]
    exact (word_read _ _ _).symm
  | inr i => simp [config,line]

theorem Has.recover (h : Has c U) (e : Pos A ≃ Fin n) :
    (Amplifier.block n c.aux (Wired.compile c e)).submatrix (word e) (word e) = U := by
  ext i j
  rw [Matrix.submatrix_apply,Amplifier.block_entry,←encode,←encode]
  exact h.entry _ _ (initial_holds e _) i j

theorem exact_entry {B : Type} [Fintype B] [DecidableEq B] {l : List (Gate n)}
    {x : B → State n} {V : Sq B} (h : Acts l x x V 0) (hx : Function.Injective x) (i j : B) :
    run l (x i) (x j) = V i j := by
  have he := congrArg (fun M => M (x i) j) (Amplifier.exact_iff.mp h)
  dsimp only at he
  rw [move_col] at he
  simpa only [Matrix.mul_apply,move,of_apply,hx.eq_iff,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,if_true] using he

end UnitaryQFT.Preprocessing.Wired
