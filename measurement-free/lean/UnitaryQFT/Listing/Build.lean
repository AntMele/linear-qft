import UnitaryQFT.Listing.Work
import LinearQFT.Uniform.Partition

/-! The integer algorithm of Section V. It constructs one short
circuit at a dyadic width and uses it to output both lists.
The source is evaluated once, before the overlapping scan. -/
namespace UnitaryQFT.Preprocessing.Listing
open LinearQFT LinearQFT.Circuit Matrix
open LinearQFT.Blocks
open LinearQFT.Assembly (mirror reflected reflect_twice mirror_bit mirror_step mirror_done
  reflected_bit rev_val reflected_out bit_low bit_high_join)


structure Source (P : ℕ) where
  workBits : ℕ
  gates : List (Gate (P+workBits))

structure Output (n : ℕ) where
  workBits : ℕ
  plain : List (Gate (n+workBits))
  controlled : List (Gate (1+n+(workBits+1)))

def Output.streams {n : ℕ} (u : Output n) :=
  (Binary.write u.plain,Binary.write u.controlled)

def Source.Spec {P : ℕ} (u : Source P) (G k : ℕ) : Prop :=
  u.workBits ≤ G*P ∧ u.gates.length ≤ G*P ∧
  Acts u.gates (line u.workBits) (line u.workBits) (qft P) (1/2^k)

def width (K n m : ℕ) := blockSize (5*K) n m

def produce {b n L : ℕ} (s : Layout b n L) (u : Source (2*b)) : Output n :=
  let v := emit u.gates s
  ⟨2*b+u.workBits,v,Control.withControl v⟩

def blocks (K n m : ℕ) (hn : 0 < n) :=
  LinearQFT.Uniform.partition (width K n m) n (by unfold width blockSize; positivity) hn

def build (gen : ∀ P : ℕ, Source P) (K n m : ℕ) (hn : 0 < n) :=
  let u := gen (2*width K n m)
  produce (blocks K n m hn).2 u

/-- All charges incurred after receiving the short list. -/
def overhead (gen : ∀ P : ℕ, Source P) (K n m : ℕ) (hn : 0 < n) :=
  let u := gen (2*width K n m)
  work u.gates (blocks K n m hn).2

def Output.Valid {n : ℕ} (v : Output n) (m C : ℕ) (ε : ℝ) : Prop :=
  v.workBits+1 ≤ C * bits n m ∧
  v.plain.length ≤ C*(n+m) ∧ v.controlled.length ≤ C*(n+m) ∧
  Meets v.plain (plainWires n) (qft n) ε ∧
  Meets v.controlled (controlledWires n) (ctrl (qft n)) ε ∧
  Binary.decode _ v.streams.1 = some v.plain ∧
  Binary.decode _ v.streams.2 = some v.controlled

variable {K n m b G L : ℕ} {ε : ℝ}

theorem scale (hk : 0 < K) (hn : 0 < n) (m : ℕ) :
    let b := width K n m
    (∃ p : ℕ, 2*b = 2^p) ∧ K*(bits n m + 4 + 1) ≤ 2*b ∧
    bits n m + 4 ≤ b ∧ b ≤ 2*(5*K)*bits n m := by
  intro b
  obtain ⟨hl,hu⟩ := block_range (C:=5*K) (by omega) hn m
  have ht := (bit_range hn m).1
  have hg := Nat.mul_le_mul_right (bits n m) (show 5 ≤ 5*K by omega)
  change 5*K * bits n m ≤ b at hl
  refine ⟨⟨Nat.clog 2 (5*K*bits n m)+1,?_⟩,?_,by omega,hu⟩
  · rw [pow_succ,mul_comm]
    rfl
  · have := Nat.mul_le_mul_left K (show bits n m + 4 + 1 ≤ 10*bits n m by omega)
    linarith

def volumeFactor (K G : ℕ) := (8*(G+9)+2)*(5+20*K)
def budget (K G : ℕ) := workFactor K G + 1 + 75*volumeFactor K G

theorem limits (s : Layout b n L) {u : Source (2*b)} (hs : u.Spec G (bits n m + 4))
    (hb : b ≤ 2*(5*K)*bits n m) :
    (produce s u).workBits+1 ≤ budget K G * bits n m ∧
    (produce s u).plain.length ≤ budget K G*(n+m) ∧
    (produce s u).controlled.length ≤ budget K G*(n+m) := by
  have hn := s.dimensions.2.1
  have ht := (bit_range hn m).1
  have ha := (resources s hb hs.1).1
  have hh : volume n b L ≤ (5+20*K)*(n+m) := by
    have := (call_bound s).2
    have h := hb.trans (Nat.mul_le_mul_left _ (bit_range hn m).2)
    unfold volume
    linarith
  have hg : (emit u.gates s).length ≤ volumeFactor K G*(n+m) := by
    rw [volumeFactor,mul_assoc]
    exact (emit_bound s _ hs.2.1).trans (Nat.mul_le_mul_left _ hh)
  have hc := (Control.withControl_size _).trans (Nat.mul_le_mul_left 75 hg)
  dsimp only [produce,budget]
  simp only [add_mul,one_mul,mul_assoc 75]
  omega

theorem produce_valid (s : Layout b n L) {u : Source (2*b)} (hs : u.Spec G (bits n m + 4))
    (hl : bits n m + 4 ≤ b) (hb : b ≤ 2*(5*K)*bits n m)
    (he : 1/(2:ℝ)^m ≤ ε) : (produce s u).Valid m (budget K G) ε := by
  obtain ⟨hw,hg,hc⟩ := limits s hs hb
  obtain ⟨hp,ht⟩ := guarantees (m:=m) s hs.2.2 hl he
  exact ⟨hw,hg,hc,hp,ht,Binary.decode_write _,Binary.decode_write _⟩

end UnitaryQFT.Preprocessing.Listing
