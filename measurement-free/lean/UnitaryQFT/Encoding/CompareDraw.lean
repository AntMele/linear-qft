import UnitaryQFT.Encoding.CompareLeading
import UnitaryQFT.Encoding.GroupBitsWeight

/-!
Comparison in the actual sparse draw. The inputs to this stage are
the group bits, the independent comparison word, and circuits giving
the validity bit and the number of occupied rows. Only valid keys
need to meet the bounds on the two counts.
-/

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset

variable {a n k m c g : ℕ}

abbrev Raw (a n k m : ℕ) := Word 2 × Word a × Flags n k × Word m

def rawSeed (u : Raw a n k m) : Seed a n k m :=
  (⟨u.1.val,ZMod.val_lt u.1⟩,⟨u.2.1.val,ZMod.val_lt u.2.1⟩,u.2.2.1,
    ⟨u.2.2.2.val,ZMod.val_lt u.2.2.2⟩)

def rawKey (u : Raw a n k m) : Key a n k :=
  ((rawSeed u).2.1, readGroups u.2.2.1)

def acceptsSub (valid : Finset (Key a n k)) (h : Key a n k → ℕ) (u : Raw a n k m) :=
  decide (draw valid h (rawSeed u) = some (some (rawKey u)))

def rawValid (valid : Finset (Key a n k)) (u : Raw a n k m) :=
  decide (rawKey u ∈ valid)

def rawCount (h : Key a n k → ℕ) (u : Raw a n k m) :=
  ((h (rawKey u) : ℕ) : Word (countWidth m))

private theorem groupProj : Projection (fun u : Raw a n k m => u.2.2.1) :=
  Projection.fst.comp (Projection.snd.comp Projection.snd)

private theorem mainTest (a n k m : ℕ) :
    Computes (fun u : Raw a n k m => decide ((rawSeed u).1 = 0)) 112 := by
  have hp (i : Fin 2) : Projection (fun u : Raw a n k m => bit u.1 i) :=
    fun _ => .inr ⟨.inl i,fun _ => rfl⟩
  have hh := Computes.every (f := fun u : Raw a n k m => fun i : Fin 2 => !bit u.1 i)
    (fun i => (Computes.proj (hp i)).negate)
  convert hh using 1
  funext u
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro h i
    have hz : u.1.val = 0 := congrArg Fin.val h
    simp [bit,hz]
  · intro h
    have hz : u.1 = 0 := bit_ext fun i => by rw [at_word,at_word,h,bit_zero]
    apply Fin.ext
    change u.1.val = 0
    simp [hz]

def compareBudget (n k m c g : ℕ) :=
  c + g + 200*(n+1)*(k+1)*(countWidth m+1) + 1041*m+3000

theorem compute_acceptsSub {valid : Finset (Key a n k)} {h : Key a n k → ℕ}
    (hv : Computes (rawValid (m:=m) valid) c)
    (hh : Computes (rawCount (m:=m) h) g)
    (hb : ∀ x ∈ valid, weight x + 2 ≤ h x ∧ h x ≤ m) :
    Computes (acceptsSub (m:=m) valid h) (compareBudget n k m c g) := by
  have hg := (compute_groups n k).pre (groupProj (a:=a) (m:=m))
  have hw := hg.seq (compute_exponent a n k (countWidth m))
  have hr : Projection (fun u : Raw a n k m => u.2.2.2) :=
    Projection.snd.comp (Projection.snd.comp Projection.snd)
  have hc := (leading_compute (M:=m) (hh.pair hw) (Computes.proj hr)).negate
  have hs := (compute_clean n k).pre (groupProj (a:=a) (m:=m))
  have hf := (mainTest a n k m).conjunction (hs.conjunction (hv.conjunction hc))
  have hm := hf.mono (show _ ≤ compareBudget n k m c g by
    simp only [compareBudget,addBudget]
    ring_nf
    omega)
  convert hm using 1
  · funext u
    apply Bool.eq_iff_iff.mpr
    simp only [acceptsSub,decide_eq_true_eq,draw_key,Bool.and_eq_true,rawValid, Bool.not_not]
    change (_ ∧ _ = _ ∧ (clean u.2.2.1 ∧ _ = _) ∧ _ ∧ _) ↔ _
    by_cases hv' : rawKey u ∈ valid
    · obtain ⟨h₁,h₂⟩ := hb _ hv'
      have ht := (width_count m).2.1
      have ha : (rawCount h u).val = h (rawKey u) := ZMod.val_natCast_of_lt (by omega)
      have hd : (exponent a (readGroups u.2.2.1) : Word (countWidth m)).val =
          weight (rawKey u) := ZMod.val_natCast_of_lt (by
        change weight (rawKey u) < _
        omega)
      rw [ZMod.val_sub (by rw [ha,hd];omega),ha,hd]
      simp [rawKey,rawSeed,leading]
    · simp [hv']


abbrev Selection (a n k : ℕ) := (Bool × Bool) × Word a × Panel n k

def selection (valid : Finset (Key a n k)) (h : Key a n k → ℕ) (u : Raw a n k m) :
    Selection a n k :=
  ((decide ((rawSeed u).1 = 0), acceptsSub valid h u), u.2.1, readGroups u.2.2.1)

def interpret (s : Selection a n k) : Option (Option (Key a n k)) :=
  if s.1.1 then
    if s.1.2 then some (some (⟨s.2.1.val,ZMod.val_lt s.2.1⟩,s.2.2)) else none
  else some none

theorem selection_exact (valid : Finset (Key a n k)) (h : Key a n k → ℕ) (u : Raw a n k m) :
    interpret (selection valid h u) = draw valid h (rawSeed u) := by
  simp only [selection,interpret,acceptsSub,rawKey,draw,rawSeed,decide_eq_true_eq]
  split_ifs <;> simp_all

set_option synthInstance.maxSize 4096 in
theorem selection_gates {valid : Finset (Key a n k)} {h : Key a n k → ℕ}
    (hv : Computes (rawValid (m:=m) valid) c)
    (hh : Computes (rawCount (m:=m) h) g)
    (hb : ∀ x ∈ valid, weight x + 2 ≤ h x ∧ h x ≤ m) :
    let b := width (Selection a n k) + (112 + compareBudget n k m c g + (0+n*(k*51)))
    Alphabet (move (write (selection (m:=m) valid h))) (9*b) b := by
  have hp : Projection (fun u : Raw a n k m => u.2.1) := Projection.fst.comp Projection.snd
  have hg := (compute_groups n k).pre (groupProj (a:=a) (m:=m))
  have hs := ((mainTest a n k m).pair (compute_acceptsSub hv hh hb)).pair
    ((Computes.proj hp).pair hg)
  exact Alphabet.of_gates (copy_compute hs)

end UnitaryQFT.Encoding.Sparse
