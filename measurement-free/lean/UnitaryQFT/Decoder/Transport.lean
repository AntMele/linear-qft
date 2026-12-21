import UnitaryQFT.Decoder.Code

/-!
Shortening pads the message with zeros and retains the original
codeword coordinates. The same failure event then works for all
shorter messages. We also pass from sets of positions to bit strings
for the common decoding event in Appendix I.
-/

noncomputable section
namespace UnitaryQFT.Voting
open LinearQFT Subword Finset
open scoped symmDiff

variable {I J Y : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype Y] [DecidableEq Y]

omit [Fintype I] [Fintype J] in
private theorem embed_add (a : I ↪ J) (X E : Finset I) :
    (X ∆ E).map a = X.map a ∆ E.map a := by
  ext j
  by_cases hj : ∃ i, a i = j
  · obtain ⟨i,rfl⟩ := hj
    simp only [mem_symmDiff,mem_map' a]
  · have hn (S : Finset I) : j ∉ S.map a :=
      fun h => hj (by obtain ⟨i,_,hi⟩ := mem_map.mp h; exact ⟨i,hi⟩)
    simp only [mem_symmDiff,hn,not_false_eq_true,false_and,or_self]

def Code.shorten {k : ℕ} (a : I ↪ J) (C : Code k J Y) : Code k I Y := by
  let read (S : Finset J) := univ.filter fun i => a i ∈ S
  have he (X : Finset I) : read (X.map a) = X := by ext; simp [read]
  refine ⟨a.trans C.data,fun X => C.enc (X.map a),fun z => read (C.dec z),?_,?_,?_⟩
  · intro X i
    exact (C.systematic _ _).trans (mem_map' a)
  · intro X E
    exact (congrArg C.enc (embed_add a X E)).trans (C.linear _ _)
  · intro P hp
    refine (Law.prob_mono _ ?_).trans (C.failure P hp)
    rintro e ⟨X,hX⟩
    exact ⟨X.map a,fun h => hX ((congrArg read h).trans (he X))⟩

theorem shorten {k : ℕ} (a : I ↪ J) (C : Code k J Y) : Nonempty (Code k I Y) :=
  ⟨C.shorten a⟩

private theorem xor_support (x y : I → Bool) :
    support (fun i => x i ^^ y i) = support x ∆ support y := by
  ext i
  simp only [support,mem_symmDiff,mem_filter,mem_univ,true_and]
  cases x i <;> cases y i <;> decide

def indicator (S : Finset I) (i : I) := decide (i ∈ S)

theorem indicator_support (x : I → Bool) : indicator (support x) = x := by
  funext i
  simp [indicator,support]

theorem support_indicator (S : Finset I) : support (indicator S) = S := by
  ext i
  simp [indicator,support]

theorem Code.common {k : ℕ} (C : Code k (Fin k) Y) (hk : 2 ≤ k)
    (hs : Fintype.card Y ≤ 4*k) :
    ∃ (enc : Bits k → Y → Bool) (dec : (Y → Bool) → Bits k),
      enc = (fun x => indicator (C.enc (support x))) ∧
      dec = (fun y => indicator (C.dec (support y))) ∧
      (∀ x i, enc x (C.data i) = x i) ∧
      (∀ x y j, enc (fun i => x i ^^ y i) j = (enc x j ^^ enc y j)) ∧
      ∀ P : Y → Law Bool, (∀ i, (P i).mass true ≤ 1/2^48) →
        (independent P).prob (commonFailure enc dec) ≤ 1/(k:ℝ)^5 := by
  let enc := fun x => indicator (C.enc (support x))
  let dec := fun y => indicator (C.dec (support y))
  refine ⟨enc,dec,rfl,rfl,?_,?_,?_⟩
  · intro x i
    simp [enc,indicator,C.systematic,support]
  · intro x y j
    have hh := xor_support (enc x) (enc y)
    simp only [enc,support_indicator] at hh
    unfold enc
    rw [xor_support,C.linear,← hh,indicator_support]
  · intro P hp
    have h₀ : (2:ℝ) ≤ k := by exact_mod_cast hk
    have hk' : (0:ℝ) < k := by linarith
    have hy : (Fintype.card Y:ℝ) ≤ 4*k := by exact_mod_cast hs
    have hb : (Fintype.card Y:ℝ) / (k:ℝ)^8 ≤ 1/(k:ℝ)^5 := by
      calc
        _ ≤ (k:ℝ)^3 / k^8 := by
          gcongr
          nlinarith [mul_nonneg hk'.le (show 0 ≤ (k:ℝ)^2-4 by nlinarith)]
        _ = _ := by field_simp
    refine (Law.prob_mono _ ?_).trans ((C.failure P hp).trans hb)
    rintro e ⟨x,hx⟩
    refine ⟨support x, fun he => hx ?_⟩
    unfold dec enc
    rw [xor_support,support_indicator,he,indicator_support]

end UnitaryQFT.Voting
