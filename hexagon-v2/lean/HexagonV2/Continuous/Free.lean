import HexagonV2.Continuous.Optimal

/-!
# Depth when every single-qubit operation is free

A layer without two-qubit gates does not enlarge a light cone.
Thus the same lower bound holds after omitting such layers from
the depth count, without deleting their physical action.
-/

noncomputable section
namespace HexagonV2.Continuous
open LinearQFT LinearQFT.Circuit Finset Matrix UnitaryQFT UnitaryQFT.Preprocessing
open UnitaryQFT.Precision (mix mix_apply)
open scoped Matrix.Norms.L2Operator

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A]
  {w n m d a C : ℕ} {e : Pos A ≃ Fin w} {V : Sq A} {ε : ℝ}

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- Only layers containing at least one two-qubit gate contribute. -/
def chargedLayers {ι : Type} (M : Model ι w) : List (List ι) → ℕ
  | [] => 0
  | l :: ls => chargedLayers M ls + if M.pairs l = 0 then 0 else 1

theorem charged_le {ι : Type} (M : Model ι w) (ls : List (List ι)) :
    chargedLayers M ls ≤ ls.length := by
  induction ls with
  | nil => exact le_rfl
  | cons l ls ih =>
    rw [chargedLayers,List.length_cons]
    split <;> omega

/-- A layer of only single-qubit gates can alter an operator but cannot
increase the number of wires in its support. -/
theorem forward {ι : Type} (M : Model ι w) {ls : List (List ι)} (hl : ∀ l ∈ ls, M.layer l)
    (S : Finset (Fin w)) :
    ∃ T : Finset (Fin w), T.card ≤ 2^chargedLayers M ls * S.card ∧
      ∀ O, Supported S O → Supported T (M.eval ls.flatten * O * (M.eval ls.flatten)ᴴ) := by
  induction ls generalizing S with
  | nil => exact ⟨S,by simp [chargedLayers],fun O h => by simpa [Model.eval]⟩
  | cons l ls ih =>
    obtain ⟨T,k,_,hk,ht,hp,ha⟩ :=
      M.adjoint.one_layer (M.reverse_layer (hl l List.mem_cons_self)) S
    rw [M.reverse_pairs] at hp
    have hc : T.card ≤ 2 * S.card := by
      have := hk.trans (card_le_card inter_subset_left)
      omega
    obtain ⟨R,hr,hb⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) T
    refine ⟨R,hr.trans ?_,?_⟩
    · rw [chargedLayers]
      split
      · rename_i h
        rw [h,add_zero] at hp
        exact Nat.mul_le_mul_left _ hp
      · rw [pow_succ,mul_assoc]
        exact Nat.mul_le_mul_left _ hc
    · intro O ho
      have hh := (ha O ho).1
      rw [Model.pull,M.reverse_eval,conjTranspose_conjTranspose] at hh
      simpa only [List.flatten_cons,M.eval_append,conjTranspose_mul,Matrix.mul_assoc]
        using hb _ hh

private theorem hit_count (f : Fin n ↪ Fin w) (S : Finset (Fin w))
    (h : ∀ i j : Fin n, i.val < n/2 → n/2 ≤ j.val → f i ∈ S ∨ f j ∈ S) :
    n/2 ≤ S.card := by
  let lo (i : Fin (n/2)) : Fin n := ⟨i.val,by omega⟩
  let hi (i : Fin (n/2)) : Fin n := ⟨n/2+i.val,by omega⟩
  let pick (i : Fin (n/2)) := if f (lo i) ∈ S then lo i else hi i
  have mem (i) : f (pick i) ∈ S := by
    unfold pick
    split
    · assumption
    · exact (h (lo i) (hi i) i.isLt (by simp [hi])).resolve_left (by assumption)
  have hinj : Function.Injective pick := by
    intro i j he
    have hh := congrArg Fin.val he
    unfold pick at hh
    split_ifs at hh <;> apply Fin.ext <;> simp only [lo,hi] at hh <;> omega
  have hs : univ.image (f ∘ pick) ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  simpa only [card_image_of_injective _ (f.injective.comp hinj),card_univ,Fintype.card_fin]
    using card_le_card hs

def Circuit.pairDepth (v : Circuit w) := chargedLayers (AnyGate.model _) v.layers

theorem Circuit.pairDepth_le (v : Circuit w) : v.pairDepth ≤ v.layers.length :=
  charged_le _ _

variable {u : Circuit w}

theorem free_depth (T : Target n V) (he : ε < 1) (h : u.Approximates e V ε) :
    n/2 ≤ 12 * 2^u.pairDepth := by
  by_cases hn : 6 ≤ n
  · let M := AnyGate.model (w+u.auxiliary)
    obtain ⟨S,hs,ha⟩ := forward M (ls:=u.layers) u.legal (T.windows e hn u.auxiliary)
    have hm := hit_count (T.wire e u.auxiliary) S (T.hits e hn (M.unitary _) he h S ha)
    have hk := T.twelve e hn u.auxiliary
    exact hm.trans (hs.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hk))
  · have := Nat.one_le_pow u.pairDepth 2 (by decide)
    omega

def pairDepthMinimum (e : Pos A ≃ Fin w) (V : Sq A) (ε : ℝ) :=
  least e V ε Circuit.pairDepth

theorem free_log (T : Target n V) (hn : 50 ≤ n) (he : ε < 1)
    (h : u.Approximates e V ε) :
    Real.logb 2 (n:ℝ) ≤ 6*(u.pairDepth:ℝ) := by
  have hd := free_depth T he h
  have ht : 1 ≤ u.pairDepth := by
    by_contra! hh
    rw [show u.pairDepth=0 by omega,pow_zero] at hd
    omega
  have hv : n ≤ 2^(6*u.pairDepth) := by
    refine le_trans (b:=2^(u.pairDepth+5)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
    rw [pow_add]
    have := Nat.one_le_pow u.pairDepth 2 (by decide)
    norm_num
    omega
  have hb : (1:ℝ) < 2 := by norm_num
  have hh := Real.logb_le_logb_of_le hb (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ 2^(6*u.pairDepth) by exact_mod_cast hv)
  simpa only [Real.logb_pow,Real.logb_self_eq_one hb,mul_one,Nat.cast_mul,Nat.cast_ofNat]
    using hh

variable {v : Numbered w} {D : ℝ}

theorem Bounds.free (h : Bounds v e V n D ε) (T : Target n V) (hn : 50 ≤ n) (he : ε < 1) :
    Real.logb 2 (n:ℝ) ≤ 6*(pairDepthMinimum e V ε:ℝ) ∧
    pairDepthMinimum e V ε ≤ (embed v).pairDepth ∧
    ((embed v).pairDepth:ℝ) ≤ D*Real.logb 2 (n:ℝ) := by
  refine ⟨?_,least_le h.continuous Circuit.pairDepth,le_trans ?_ h.depth.2.2⟩
  · obtain ⟨u,hu,ha⟩ := least_attained h.continuous Circuit.pairDepth
    rw [pairDepthMinimum,← hu]
    exact free_log T hn he ha
  · exact_mod_cast (embed v).pairDepth_le

/-- All layers of the selected list are compared with just the layers
that use two-qubit gates in any competing realization. -/
theorem Bounds.compare_free (h : Bounds v e V n D ε) (hD : 0 ≤ D)
    (T : Target n V) (hn : 50 ≤ n) (he : ε < 1) (hu : u.Approximates e V ε) :
    (v.gates.length:ℝ) ≤ 4*D*(u.pairs:ℝ) ∧
    (v.layers.length:ℝ) ≤ 6*D*(u.pairDepth:ℝ) := by
  refine ⟨(h.compare hD hu).1,?_⟩
  rw [← embed_depth]
  exact h.depth.2.2.trans ((mul_le_mul_of_nonneg_left (free_log T hn he hu) hD).trans_eq (by ring))

end HexagonV2.Continuous
