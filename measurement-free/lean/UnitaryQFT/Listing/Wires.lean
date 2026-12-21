import UnitaryQFT.Listing.Frame
import LinearQFT.Assembly.Routing

/-! Insert a register at a given offset in a contiguous list of wires.
All the higher wires, including any workspace, move up by its width. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)

variable {n w N k o : ℕ}

def skip (o k : ℕ) {n N : ℕ} (h : N = n+k) : Fin n ↪ Fin N where
  toFun i := if i.val < o then ⟨i.val,by omega⟩ else ⟨i.val+k,by omega⟩
  inj' i j he := by
    apply Fin.ext
    have := congrArg Fin.val he
    dsimp only at this
    split_ifs at this <;> dsimp only at this <;> omega

def insert (o : ℕ) (h : N = n+k) (b : Word k) (x : State n) (i : Fin N) : Bool :=
  if lo : i.val < o then if hn : i.val < n then x ⟨i.val,hn⟩ else false
  else if hi : i.val < o+k then bit b (i.val-o)
  else x ⟨i.val-k, by omega⟩

theorem inserted (h : N = n+k) (ho : o ≤ n) : Frame (skip o k h) (insert o h) := by
  have read (b : Word k) (x : State n) (i : Fin n) : insert o h b x (skip o k h i) = x i := by
    simp only [skip,Function.Embedding.coeFn_mk]
    by_cases hh : i.val < o
    · simp [insert,hh]
    · have h₁ : ¬ i.val+k < o := by omega
      have h₂ : ¬ i.val+k < o+k := by omega
      simp [insert,hh,h₁,h₂]
  constructor
  · intro b
    refine ⟨read b,?_⟩
    intro x y j hj
    unfold insert
    split
    · next hj' =>
      have hh := hj ⟨j.val,by omega⟩
      simp [skip,hj'] at hh
    split
    · rfl
    · next hi =>
      have hh := hj ⟨j.val-k,by omega⟩
      apply False.elim
      apply hh
      simp [skip,show ¬ j.val-k < o by omega,Nat.sub_add_cancel (by omega : k ≤ j.val)]
  · rintro ⟨b,x⟩ ⟨c,y⟩ he
    refine Prod.ext ?_ ?_
    · apply bit_ext
      intro i
      change Fin k at i
      have hx := congrFun he ⟨o+i.val, by omega⟩
      rw [at_word,at_word]
      simpa only [Function.uncurry,insert,show ¬o+i.val < o by omega,
        show o+i.val < o+k by omega,dif_neg, dif_pos, Nat.add_sub_cancel_left] using hx
    · funext i
      exact (read b x i).symm.trans ((congrFun he _).trans (read c y i))

/-- The first n wires contain the input, least significant bit first. -/
def line (w : ℕ) (x : Word n) (j : Fin (n+w)) : Bool :=
  if j.val < n then bit x j.val else false

theorem line_eq (n w : ℕ) : line (n:=n) w = config (plainWires n) w := by
  funext x j
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i =>
    simp [config,line,plainWires]
    rfl
  | inr i => simp [config,line]

theorem line_iso (n w : ℕ) : IsIso (move (line (n:=n) w)) := by
  rw [line_eq]
  exact loadWith_iso _ _

end UnitaryQFT.Preprocessing.Listing
