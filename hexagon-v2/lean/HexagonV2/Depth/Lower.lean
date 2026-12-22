import HexagonV2.Depth.Distinguish

/-!
# Size and depth lower bounds

We first count only the two-qubit gates and allow arbitrary unitary
one- and two-qubit operations. For Clifford+T the precision test
then gives the additional depth dependence on ε.
-/
noncomputable section
namespace HexagonV2
open Matrix LinearQFT LinearQFT.Circuit Finset UnitaryQFT UnitaryQFT.Preprocessing

variable {A : Type} [Reg A] [Fintype A] [DecidableEq A] {n a w d : ℕ} {V : Sq A}
  {ε : ℝ} {e : Pos A ≃ Fin w} {l : List (Gate (w+a))}

private theorem half {k : ℕ} (f : Fin n ↪ Fin k) (S : Finset (Fin k))
    (h : ∀ i j : Fin n, i.val < n/2 → n/2 ≤ j.val → f i ∈ S ∨ f j ∈ S) :
    n/2 ≤ S.card := by
  suffices ∃ g : Fin (n/2) → Fin k, Function.Injective g ∧ ∀ i, g i ∈ S by
    obtain ⟨g,hg,hs⟩ := this
    have hh : univ.image g ⊆ S := by
      intro i hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact hs j
    simpa only [card_image_of_injective _ hg,card_univ,Fintype.card_fin] using card_le_card hh
  by_cases ht : ∀ i : Fin n, i.val < n/2 → f i ∈ S
  · refine ⟨fun i => f ⟨i.val,by omega⟩,?_,fun i => ht _ i.isLt⟩
    exact fun _ _ he => Fin.ext (congrArg (fun z : Fin n => z.val) (f.injective he))
  · push Not at ht
    obtain ⟨i,hi,hu⟩ := ht
    refine ⟨fun j => f ⟨n/2 + j.val,by omega⟩,?_,fun j => (h i _ hi (by simp)).resolve_left hu⟩
    intro x y he
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val (f.injective he)))

/-- The gate set may be continuous. The two-qubit count does not charge
any one-qubit gates. There is no upper bound on the number a of work qubits. -/
theorem arbitrary_lower {ι : Type} (M : Model ι (w+a)) (ls : List (List ι))
    (hl : ∀ layer ∈ ls, M.layer layer) (T : Target n V) (he : ε < 1)
    (hd : Process.diamond (dataChannel e (M.eval ls.flatten)) (Process.single V) ≤ ε) :
    n/2 ≤ 12 * 2^ls.length ∧ n/2 ≤ 12 + M.pairs ls.flatten := by
  have hp : 0 < 2^ls.length := by positivity
  by_cases hn : 6 ≤ n
  · obtain ⟨S,hs,hc,ha⟩ := M.forward hl (T.windows e hn a)
    have hm := half (T.wire e a) S (T.hits e hn (M.unitary _) he hd S ha)
    have hk := T.twelve e hn a
    exact ⟨hm.trans (hs.trans (by rw [mul_comm]; gcongr)),by omega⟩
  · constructor <;> omega

theorem depth_data (T : Target n V) (hs : Scheduled l d) (he : ε < 1)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    n/2 ≤ 12 * 2^d := by
  obtain ⟨ls,rfl,hl,hh⟩ := hs
  have h := arbitrary_lower (e := e) (discreteModel (w+a)) ls hl T he
    (by rw [discrete_eval]; exact hd)
  exact h.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hh))

/-- The additive constant in the base-two logarithm is uniform in
both n and ε. -/
theorem depth_lower (T : Target n V) (P : Precision.Tests n V)
    (hp : 0 < ε) (he : ε < 1) (hs : Scheduled l d)
    (hd : Process.diamond (output l e) (Process.single V) ≤ ε) :
    Nat.clog 2 (n + precision ε) ≤ d + 5 := by
  have hw := depth_data T hs he hd
  have hq := depth_precision P hp hs hd
  have hz : 0 < 2^d := by positivity
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]; norm_num; omega

theorem ordinary_depth {l : List (Gate (n+a))} (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1)
    (hs : Scheduled l d)
    (hd : Process.diamond (output l (plainWires n)) (fourierChannel n) ≤ ε) :
    Nat.clog 2 (n + precision ε) ≤ d + 5 :=
  depth_lower (Target.plain n) (Precision.ordinary hn) hp he hs hd

theorem controlled_depth {l : List (Gate (1+n+a))} (hn : 4 ≤ n) (hp : 0 < ε) (he : ε < 1)
    (hs : Scheduled l d)
    (hd : Process.diamond (output l (controlledWires n)) (Process.single (ctrl (qft n))) ≤ ε) :
    Nat.clog 2 (n + precision ε) ≤ d + 5 :=
  depth_lower (Target.controlled n) (Precision.controlled hn) hp he hs hd

end HexagonV2
