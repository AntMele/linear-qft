import LinearQFT.Factory.Interaction

/-!
Parallel syndrome extraction on a complete check matrix. The two resource
halves cross in opposite directions. A faulty check can affect the data's
second label. Its first label is recorded along with the intended row sum.
-/

noncomputable section
namespace LinearQFT.Factory
open Resource Decoder Decoder.Graph Matrix Finset

variable {m h p : ℕ}

def network (p : ℕ) : List (Edge m h) → Sq (Joint p m h)
  | [] => 1
  | e :: l => interact p e * network p l

theorem network_iso (p : ℕ) (l : List (Edge m h)) : IsIso (network p l) := by
  induction l with
  | nil => exact iso_one
  | cons e l ih => exact (interact_iso p e).mul ih

def dataAfter (l : List (Edge m h)) (x : Batch p m) (c : Batch p h) : Batch p m :=
  fun i => ((x i).1, (x i).2 - (l.map (fun e => if e.1 = i then (c e.2).2 else 0)).sum)

def checkAfter (l : List (Edge m h)) (x : Batch p m) (c : Batch p h) : Batch p h :=
  fun j => ((c j).1 + (l.map (fun e => if e.2 = j then (x e.1).1 else 0)).sum, (c j).2)

theorem data_cons (e : Edge m h) (l : List (Edge m h)) (x : Batch p m) (c : Batch p h) :
    dataAfter (e :: l) x c = Function.update (dataAfter l x c) e.1
      (((dataAfter l x c) e.1).1, ((dataAfter l x c) e.1).2 - ((checkAfter l x c) e.2).2) := by
  funext i
  by_cases hi : i = e.1
  · subst i
    rw [Function.update_self]
    simp [dataAfter, checkAfter, sub_sub, add_comm]
  · rw [Function.update_of_ne hi]
    simp [dataAfter, Ne.symm hi]

theorem check_cons (e : Edge m h) (l : List (Edge m h)) (x : Batch p m) (c : Batch p h) :
    checkAfter (e :: l) x c = Function.update (checkAfter l x c) e.2
      (((checkAfter l x c) e.2).1 + ((dataAfter l x c) e.1).1, ((checkAfter l x c) e.2).2) := by
  funext j
  by_cases hj : j = e.2
  · subst j
    rw [Function.update_self]
    simp [dataAfter, checkAfter]
    abel
  · rw [Function.update_of_ne hj]
    simp [checkAfter, Ne.symm hj]

theorem network_labels (l : List (Edge m h)) (x : Batch p m) (c : Batch p h) :
    network p l *ᵥ pairKet (productState x) (productState c) =
      pairKet (productState (dataAfter l x c)) (productState (checkAfter l x c)) := by
  induction l with
  | nil =>
    have hd : dataAfter ([] : List (Edge m h)) x c = x := by funext i; simp [dataAfter]
    have hc : checkAfter ([] : List (Edge m h)) x c = c := by funext j; simp [checkAfter]
    rw [network, one_mulVec, hd, hc]
  | cons e l ih =>
    rw [network, ← mulVec_mulVec, ih, interact_labels, data_cons, check_cons]

theorem data_clean (l : List (Edge m h)) (x : Batch p m) : dataAfter l x 0 = x := by
  induction l with
  | nil => funext i; simp [dataAfter]
  | cons e l ih =>
    rw [data_cons, ih]
    simp [checkAfter]

theorem check_clean (G : Graph m h) (x : Batch p m) :
    checkAfter G.interactions x 0 = phaseLabels (G.sums (us x)) := by
  funext j
  simp only [checkAfter, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, zero_add,
    phaseLabels, sums, us]
  rw [G.sum_at (fun i => (x i).1) j]

theorem extract_clean (G : Graph m h) (x : Batch p m) :
    network p G.interactions *ᵥ pairKet (productState x) (clean p h) =
      pairKet (productState x) (productState (phaseLabels (G.sums (us x)))) := by
  rw [clean, network_labels, data_clean, check_clean]

end LinearQFT.Factory
