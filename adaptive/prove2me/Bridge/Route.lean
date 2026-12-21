import Bridge.Frame
import Bridge.OutputInput

/-! Bring the live data back to the output wires using two-qubit swaps. -/
noncomputable section
namespace LinearQFT.Bridge
open Circuit Matrix QAlgorithms ConstOverheadCompile.Main

def initial (n a : ℕ) : Place (n+a) (Word n) := Fin.castAddEmb a

theorem enc_initial (n a : ℕ) : enc (initial n a) = input n a := by
  have he (x : Word n) :
      Fin.append (bitsEquiv n x) (fun _ : Fin a => false) = loc (initial n a) x := by
    apply loc_eq
    · intro i
      exact Fin.append_left _ _ i
    · intro i
      refine Fin.addCases (fun j hj => (hj ⟨j,rfl⟩).elim) (fun j _ => ?_) i
      exact Fin.append_right _ _ j
  ext z x
  simp only [enc, col, input, of_apply, he]

variable {w : ℕ} {A : Type} [Reg A]

private def swapTwo : Matrix (Qubits 2) (Qubits 2) ℂ :=
  col (fun z => z ∘ Equiv.swap 0 1)

private theorem swapTwo_mem : (⟨2, swapTwo⟩ : Gate) ∈ ArbGates := by
  refine ⟨Or.inr rfl, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  change star swapTwo * swapTwo = 1
  ext u v
  have he : v ∘ Equiv.swap 0 1 = u ∘ Equiv.swap 0 1 ↔ u = v := by
    constructor
    · intro h
      funext i
      simpa using (congrFun h (Equiv.swap 0 1 i)).symm
    · rintro rfl
      rfl
  rw [swapTwo, mul_col, Matrix.star_eq_conjTranspose, conjTranspose_apply, Matrix.one_apply]
  simp [col, he]

private def pairWires {i j : Fin w} (h : i ≠ j) : Fin 2 ↪ Fin w :=
  ⟨![i,j], by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [h, Ne.symm h]⟩

private theorem swap_entry {i j : Fin w} (h : i ≠ j) (y z : Qubits w) :
    embedOp swapTwo (pairWires h) y z = if y = z ∘ Equiv.swap i j then 1 else 0 := by
  have onPair (k : Fin 2) :
      Equiv.swap i j (pairWires h k) = pairWires h (Equiv.swap 0 1 k) := by
    fin_cases k
    · change Equiv.swap i j i = pairWires h (Equiv.swap 0 1 0)
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
      rfl
    · change Equiv.swap i j j = pairWires h (Equiv.swap 0 1 1)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      rfl
  have offPair (t : Fin w) (ht : t ∉ Set.range (pairWires h)) : Equiv.swap i j t = t :=
    Equiv.swap_apply_of_ne_of_ne (fun hi => ht ⟨0,hi.symm⟩) (fun hj => ht ⟨1,hj.symm⟩)
  simp only [embedOp, swapTwo, col, of_apply, ← ite_and]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨ho, hi⟩
    funext t
    by_cases ht : t ∈ Set.range (pairWires h)
    · obtain ⟨k,rfl⟩ := ht
      rw [Function.comp_apply, onPair]
      exact congrFun hi k
    · rw [Function.comp_apply, offPair t ht, ho t ht]
  · rintro rfl
    exact ⟨fun t ht => congrArg z (offPair t ht), funext fun k => congrArg z (onPair k)⟩

private theorem swap_place (x : Place w A) {i j : Fin w} (h : i ≠ j) :
    Step (enc x) (enc (x.trans (Equiv.swap i j).toEmbedding)) 1 := by
  let y := x.trans (Equiv.swap i j).toEmbedding
  have he (a : A) : loc x a ∘ Equiv.swap i j = loc y a := by
    apply loc_eq
    · intro k
      change loc x a (Equiv.swap i j (Equiv.swap i j (x k))) = _
      rw [Equiv.swap_apply_self, loc_on]
    · intro t ht
      apply loc_off
      rintro ⟨k,hk⟩
      exact ht ⟨k, (congrArg (Equiv.swap i j) hk).trans (Equiv.swap_apply_self i j t)⟩
  apply Step.gate ⟨⟨2, swapTwo⟩, swapTwo_mem, pairWires h⟩
  change embedOp swapTwo (pairWires h) * col (loc x) = col (loc y)
  ext z a
  rw [mul_col, swap_entry, he]
  rfl

/-- Each swap fixes one more bit and leaves every previously fixed bit in place. -/
private theorem route_aux (x y : Place w A) (s : Finset (Pos A))
    (hf : ∀ i, i ∉ s → x i = y i) : Step (enc x) (enc y) s.card := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    have : x = y := Function.Embedding.ext fun i => hf i (by simp)
    rw [this, Finset.card_empty]
    exact Step.refl _
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi]
    by_cases h : x i = y i
    · apply (ih x ?_).mono (by omega)
      intro k hk
      by_cases hki : k = i
      · exact hki ▸ h
      · exact hf k (by simp [hki, hk])
    · let z := x.trans (Equiv.swap (x i) (y i)).toEmbedding
      have hz : ∀ k, k ∉ s → z k = y k := by
        intro k hk
        change Equiv.swap (x i) (y i) (x k) = y k
        by_cases hki : k = i
        · subst k
          exact Equiv.swap_apply_left _ _
        have he := hf k (by simp [hki, hk])
        rw [Equiv.swap_apply_of_ne_of_ne (x.injective.ne hki)
          (he ▸ y.injective.ne hki), he]
      rw [Nat.add_comm]
      exact (swap_place x h).then (ih z hz)

theorem route {n a : ℕ} (x y : Place (n+a) (Word n)) :
    Step (enc x) (enc y) n := by
  have h := route_aux x y Finset.univ (by simp)
  rwa [Finset.card_univ, ← width, width_word] at h

end LinearQFT.Bridge
