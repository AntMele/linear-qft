import LinearQFT.Circuit.Routing

/-! The two controlled arithmetic operations on each incidence of H. -/

noncomputable section
namespace LinearQFT.Circuit
open Factory Decoder Decoder.Graph Resource Matrix

variable {A B I J : Type} [Reg A] [Reg B] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {P g a p m h d : ℕ}

theorem Wiring.zip (A B C D : Type) [Reg A] [Reg B] [Reg C] [Reg D] :
    Wiring (Equiv.prodProdProdComm A B C D) := by
  rintro ((i|i)|(i|i))
  · exact ⟨Sum.inl (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), fun _ => rfl⟩
  · exact ⟨Sum.inl (Sum.inr i), fun _ => rfl⟩
  · exact ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩

def applyPair (f : A × B → A × B) (i : I) (j : J) (z : (I → A) × (J → B)) :=
  (Function.update z.1 i (f (z.1 i,z.2 j)).1, Function.update z.2 j (f (z.1 i,z.2 j)).2)

omit [Reg A] [Fintype I] in
theorem split_update (x : I → A) (i : I) (a : A) :
    (Equiv.funSplitAt i A).symm (a,fun k => x k.val) = Function.update x i a := by
  funext k
  by_cases hk : k = i
  · subst k; simp [Equiv.funSplitAt_symm_apply]
  · simp [Equiv.funSplitAt_symm_apply,hk]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem Reversible.pair_at {f : A × B → A × B} (hf : Reversible P f g a) (i : I) (j : J) :
    Reversible P (applyPair f i j) g a := by
  have he := ((Wiring.split i A).prod (Wiring.split j B)).trans (Wiring.zip _ _ _ _)
  apply ((hf.left _).view he).change
  rintro ⟨x,y⟩
  exact Prod.ext (split_update x i _) (split_update y j _)

theorem add_first (hp : 3 ≤ P) (p : ℕ) (e : Edge m h) :
    Gates P (perm (addFirst p e)) (42*p+1) 1 := by
  have hc := (((add_cost hp p).left (Pair p)).view (Wiring.zip _ _ _ _)).pair_at e.1 e.2
  apply hc.permute
  rintro ⟨x,y⟩
  change (Function.update x e.1 (x e.1),
      Function.update y e.2 ((y e.2).1 + (x e.1).1, (y e.2).2)) = _
  rw [Function.update_eq_self]
  rfl

theorem sub_second (hp : 3 ≤ P) (p : ℕ) (e : Edge m h) :
    Gates P (perm (subSecond p e)) (42*p+1) 1 := by
  have hc := ((((sub_cost hp p).view (Wiring.comm _ _)).right (Pair p)).view
    (Wiring.zip _ _ _ _)).pair_at e.1 e.2
  apply hc.permute
  rintro ⟨x,y⟩
  change (Function.update x e.1 ((x e.1).1, (x e.1).2 - (y e.2).2),
    Function.update y e.2 (y e.2)) = _
  rw [Function.update_eq_self]
  rfl

theorem network_list (hp : 3 ≤ P) (p : ℕ) (l : List (Edge m h)) :
    Gates P (network p l) (l.length * (84*p+2)) 1 := by
  induction l with
  | nil =>
    rw [network, List.length_nil, zero_mul]
    exact Gates.skip.mono le_rfl (by decide)
  | cons e l ih =>
    rw [network, List.length_cons, Nat.succ_mul, interact]
    exact (((sub_second hp p e).mul (add_first hp p e)).mul ih).mono (by omega) (by decide)

theorem network_cost (hp : 3 ≤ P) (p : ℕ) {G : Graph m h} (hr : G.Regular d) :
    Gates P (network p G.interactions) (d*m * (84*p+2)) 1 := by
  rw [← interaction_count hr]
  exact network_list hp _ _

end LinearQFT.Circuit
