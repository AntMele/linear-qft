import UnitaryQFT.Wired.Correlate

/-! Write a Boolean predicate into a flag by controlling its sign between two Hadamards. The comparison against zero also covers a word of width zero. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {A B : Type} [Reg A] [Reg B] {n s g : ℕ}

def boolOrder : Pos Bool ≃ Fin 1 := finOneEquiv.symm

def hgate : Circuit Bool := literal (a:=0) boolOrder (spread 1)

theorem hgate_size : Size hgate 1 := (literal_size _ _).mono (by simp [spread_length])

theorem hgate_has : Has hgate hadamard := by
  convert literal_has (a:=0) boolOrder (spread 1) using 1
  ext i j
  rw [submatrix_apply,spread_entries,Fin.prod_univ_one]
  have he (i : Bool) : config boolOrder 0 i 0 = i :=
    (initial_holds boolOrder 0).read i ()
  rw [he,he]

def compare (s : ℕ) (b inv : Bool) (digits : ℕ → Bool) : Circuit (Word s) :=
  literal (a:=s+1) (wordOrder s) (Amplifier.compareSign s b inv digits)

theorem compare_size (s : ℕ) (b inv : Bool) (digits : ℕ → Bool) :
    Size (compare s b inv digits) (441*s+65) := by
  apply (literal_size _ _).mono
  have := Amplifier.compareSize s b inv digits
  omega

theorem compare_has (b inv : Bool) (digits : ℕ → Bool) {t : ℕ} (ht : t < 2^s)
    (hd : ∀ i < s, digits i = t.testBit i) :
    Has (compare s b inv digits) (diagonal fun y => Amplifier.sign inv (Amplifier.initial b y.val t)) := by
  have he := literal_has (a:=s+1) (wordOrder s) (Amplifier.compareSign s b inv digits)
  change Has (compare s b inv digits)
    ((run _).submatrix (config (plainWires s) (s+1)) (config (plainWires s) (s+1))) at he
  rw [←line_eq] at he
  convert he using 1
  ext i j
  rw [submatrix_apply,Amplifier.compareRun _ _ _ ht hd]
  have hi : Function.Injective (line (n:=s) (s+1)) := by
    rw [line_eq]
    exact (initial_holds _ _).injective
  by_cases hij : i = j <;> simp [Matrix.one_apply,hi.eq_iff,hij]

def nzSign (s : ℕ) := compare s true true (fun _ => false)

theorem nz_has (s : ℕ) :
    Has (nzSign s) (diagonal fun x => if x = 0 then 1 else (-1 : ℂ)) := by
  have h := compare_has true true (s:=s) (t:=0) (fun _ => false) (by positivity)
    (by intro i _; simp)
  convert h using 1
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [Amplifier.sign,Amplifier.initial,ZMod.val_eq_zero,hi]

theorem Has.leftD [DecidableEq A] {c : Circuit A} {f : A → ℂ}
    (h : Has c (diagonal f)) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.left c B) (diagonal fun z => f z.1) := by
  convert h.left B using 1
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases h : u = v <;> simp [diagonal_apply,h,onLeft_apply]

theorem Has.rightD [DecidableEq A] {c : Circuit A} {f : A → ℂ}
    (h : Has c (diagonal f)) (B : Type) [Reg B] [DecidableEq B] :
    Has (Wired.right c B) (diagonal fun z => f z.2) := by
  convert h.right B using 1
  ext ⟨u,i⟩ ⟨v,j⟩
  by_cases h : u = v <;> simp [diagonal_apply,h,onRight_apply]

def mark (e : Pos A ≃ Fin n) (c : Circuit A) : Circuit (Bool × A) :=
  let v := left hgate A
  seq (seq v (conditional e c)) v

theorem mark_size {c : Circuit A} (h : Size c g) (e : Pos A ≃ Fin n) :
    Size (mark e c) (76*g+3) :=
  (((hgate_size.left A).seq (h.conditional e)).seq (hgate_size.left A)).mono (by omega)

theorem mark_has [Fintype A] [DecidableEq A] {c : Circuit A} {f : A → Bool}
    (h : Has c (diagonal fun z => if f z then -1 else 1)) (e : Pos A ≃ Fin n) :
    Has (mark e c) (move fun z => (z.1 ^^ f z.2,z.2)) := by
  have hv := hgate_has.left A
  convert (hv.seq (h.conditional e)).seq hv using 1
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,onLeft_apply,ctrl,branches_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,
    Finset.sum_ite_eq',Finset.sum_ite_eq,mem_univ,if_true]
  by_cases he : x = y
  · subst y
    cases i <;> cases j <;> cases hf : f x <;>
      simp [move,hf,LinearQFT.hadamard] <;> ring_nf <;> rw [Control.half] <;> ring
  · simp [move,he]

end UnitaryQFT.Preprocessing.Wired
