import LinearQFT.Fourier.Bits

/-! Explicit, duplicate-free input lists for the ordinary and controlled
Fourier circuits. The words appear in increasing numerical order. -/
namespace UnitaryQFT.Preprocessing
open LinearQFT

def words (n : ℕ) : List (Word n) :=
  List.ofFn fun i : Fin (2^n) => (i.val : Word n)

def controlledWords (n : ℕ) : List (Bool × Word n) := [false,true] ×ˢ words n

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  apply List.nodup_ofFn.mpr
  intro i j h
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at he
  exact Fin.ext he

theorem mem_words {n : ℕ} (x : Word n) : x ∈ words n :=
  List.mem_ofFn.mpr ⟨⟨x.val,x.val_lt⟩,ZMod.natCast_zmod_val x⟩

theorem controlledWords_nodup (n : ℕ) : (controlledWords n).Nodup :=
  List.Nodup.product (by decide) (words_nodup n)

theorem mem_controlledWords {n : ℕ} (x : Bool × Word n) : x ∈ controlledWords n :=
  List.mem_product.mpr ⟨by cases x.1 <;> simp,mem_words x.2⟩

end UnitaryQFT.Preprocessing
