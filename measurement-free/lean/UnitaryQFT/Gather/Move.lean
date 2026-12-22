import UnitaryQFT.Gather.Scan

/-! Each compaction gives a bijection on marked slots. Extend the forward map arbitrarily on inactive slots and use it to identify the return wires. -/
namespace UnitaryQFT.Preprocessing.Wired
open LinearQFT LinearQFT.Circuit Listing Matrix Finset
open Preprocessing.Assembly
open scoped Matrix.Norms.L2Operator ComplexConjugate

open UnitaryQFT.Encoding Batch
set_option synthInstance.maxSize 8192

namespace Gather

open BitPlans BitPlans.Code Compact Replicate
variable {A B D T : Type} {m n b a d i k p w g : ℕ}
  {x : Data m p A} {y : Data n p A} {z : Data k p A}


structure Path (x : Rows m A) (y : Rows n A)
    (back : (Fin n → B) → Fin m → B) (f : Fin m → Fin n) : Prop where
  live : ∀ i, x.1 i = true → y.1 (f i) = true
  read : ∀ i, x.1 i = true → y.2 (f i) = x.2 i
  reply : ∀ i, x.1 i = true → ∀ t, back t i = t (f i)
  distinct : ∀ i j, x.1 i = true → x.1 j = true → f i = f j → i = j

theorem path {x : Rows m A} {y : Rows n A}
    {back : (Fin n → B) → Fin m → B} (h : related x y back) (hn : 0 < n) :
    ∃ f, Path x y back f := by
  obtain ⟨e,he⟩ := h
  let f (i : Fin m) := if hi : x.1 i = true then (e ⟨i,hi⟩).val else ⟨0,hn⟩
  have hh (i : Fin m) (hi : x.1 i = true) : f i = (e ⟨i,hi⟩).val := dif_pos hi
  refine ⟨f,fun i hi => ?_,fun i hi => ?_,fun i hi => ?_,fun i j hi hj he' => ?_⟩
  · rw [hh i hi];exact (e ⟨i,hi⟩).property
  · rw [hh i hi];exact (he ⟨i,hi⟩).1
  · rw [hh i hi];exact (he ⟨i,hi⟩).2
  · rw [hh i hi,hh j hj] at he'
    exact congrArg Subtype.val (e.injective (Subtype.ext he'))

theorem after {r : Reducer B} {back : (Fin n → B) → Fin m → B}
    {reply : (Fin k → B) → Fin n → B} (h : Tracks r x y back)
    (ht : related y z reply) (hk : 0 < k) :
    Tracks r x z (fun t => back (reply t)) := by
  obtain ⟨f,hf⟩ := path ht hk
  obtain ⟨tag,hg,he⟩ := h
  refine ⟨fun i j => f (tag i j), ⟨fun i j hj => hf.live _ (hg.live i j hj),
    fun i j hj => (hf.read _ (hg.live i j hj)).trans (hg.read i j hj),
    fun i j i' j' hj hj' hd => hg.distinct i j i' j' hj hj'
      (hf.distinct _ _ (hg.live i j hj) (hg.live i' j' hj') hd)⟩,fun t i => ?_⟩
  dsimp only
  rw [he]
  exact r.congr fun j hj => hf.reply _ (hg.live i j hj) t


def trim (r : Reducer B) (v : Marks m) (t : Fin m → B) (i : Fin m) :=
  if v i then t i else r.nil

theorem before {r : Reducer B} {back : (Fin k → B) → Fin n → B}
    {reply : (Fin n → B) → Fin m → B} (ht : related x y reply) (hn : 0 < n)
    (h : Tracks r y z back) : Tracks r x z (fun t => trim r x.1 (reply (back t))) := by
  obtain ⟨f,hf⟩ := path ht hn
  obtain ⟨tag,hg,he⟩ := h
  have act (i : Fin m) (j : ℕ) (hj : j < amount x i) : x.1 i = true := by
    unfold amount at hj; split at hj
    · assumption
    · omega
  have size (i : Fin m) (hi : x.1 i = true) : amount y (f i) = amount x i := by
    simp [amount,hf.live i hi,hf.read i hi,hi]
  have val (i : Fin m) (j : ℕ) (hj : j < amount x i) : j < amount y (f i) :=
    (size i (act i j hj)).symm ▸ hj
  refine ⟨fun i j => tag (f i) j,⟨fun i j hj => hg.live _ j (val i j hj),
    fun i j hj => ?_,fun i j i' j' hj hj' hd => ?_⟩,fun t i => ?_⟩
  · rw [hg.read (f i) j (val i j hj),hf.read _ (act i j hj)]
  · obtain ⟨hh,hj''⟩ := hg.distinct _ _ _ _ (val i j hj) (val i' j' hj') hd
    exact ⟨hf.distinct _ _ (act i j hj) (act i' j' hj') hh,hj''⟩
  · dsimp only [trim]
    cases hi : x.1 i
    · simp [amount,hi,Reducer.scan]
    · rw [if_pos rfl,hf.reply i hi,he,size i hi]

theorem size_pos (c : Machine) (k : ℕ) : 0 < c.size (2^k) := by
  by_contra! h
  have := c.room (2^k)
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at this
  exact not_lt_of_ge this (by positivity)

end Gather

end UnitaryQFT.Preprocessing.Wired
