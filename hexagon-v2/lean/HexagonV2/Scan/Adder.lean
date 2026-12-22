import HexagonV2.Scan.Add

/-!
# A linear-size, logarithmic-depth modular adder
-/

noncomputable section
namespace HexagonV2.Scan
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open HexagonV2.Physical HexagonV2.Arithmetic
open scoped Kronecker Matrix.Norms.L2Operator

variable {A B C I J : Type} [Fintype A] [DecidableEq A] [Reg A]
  [Fintype B] [DecidableEq B] [Reg B] [Fintype C] [DecidableEq C] [Reg C]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {c n m q k K l u g s p a b d : ℕ}


set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 600000


theorem adder :
    ∃ c : ℕ, ∀ (b : Bool) (n : ℕ), Computes (result (n:=n) b)
      (c*(n+1)) (c*(Nat.clog 2 n+1)) := by
  obtain ⟨a,ha⟩ := Local.uniform Digit Digit
  obtain ⟨b,hb⟩ := Local.of_fun action
  obtain ⟨c,hc⟩ := cost Bool
  obtain ⟨d,hd⟩ := Local.uniform (Digit × Step Bool) Bool
  refine ⟨a+b+c+d+18,?_⟩
  intro t n
  have hh := ((ha (chooseDigit t)).rows (Fin n)).input (join_layout n).symm
  have h₁ := (Computes.copy (Fin n → Digit)).fork ((hb.rows (Fin n)).seq (hc n))
  have h₂ := ((hd (emit t)).rows (Fin n)).input (split_layout _ _ _).symm
  have ht := ((hh.seq (h₁.seq h₂)).output (word_wire n).symm)
  apply (ht.change (v:=result t) (fun z => addition t z)).mono
  · simp only [Fintype.card_fin,width_array,Digit,width_prod,width_bool]
    ring_nf; omega
  · ring_nf; omega

def Adder (c : ℕ) :=
  ∀ (n : ℕ), Moves (fun z : Saved n => (z.1,z.2+z.1)) (c*(n+1)) (c*(Nat.clog 2 n+1))

theorem inplace : ∃ c, Adder c := by
  obtain ⟨c,hc⟩ := adder
  refine ⟨36*(c+10)+56,?_⟩
  intro n
  have hh (t : Bool) := (Pick.fst (Word n) (Word n)).compute.fork
    ((hc t n).input (Wiring.comm (Word n) (Word n)))
  have he := (hh false).asMove (hh true) (by intro x; simp [result])
  exact he.mono (by simp only [width_word,width_prod]; ring_nf; omega)
    (by ring_nf; omega)

end HexagonV2.Scan
