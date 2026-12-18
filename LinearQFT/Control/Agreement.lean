import LinearQFT.Control.Records

/-!
Two different records must first differ in the reply to the same
measurement or coin toss. In particular no future reply can affect
the address or angle of the operation currently being performed.
-/

namespace LinearQFT.Control
open Assembly Circuit

def ask : Option Wire → Bool → Pulse
  | none,b => .coin b
  | some i,b => .read i b

def Diverge (t u : Tape) := ∃ (l : Tape) (q : Option Wire) (b c : Bool) (x y : Tape),
  b ≠ c ∧ t = l ++ ask q b :: x ∧ u = l ++ ask q c :: y

def Causal (L : Traces) := ∀ t ∈ L, ∀ u ∈ L, t = u ∨ Diverge t u

variable {t u v : Tape} {w : ℕ → Bool} {L M : Traces}

theorem Diverge.before (h : Diverge t u) (v : Tape) : Diverge (v++t) (v++u) := by
  obtain ⟨l,q,b,c,x,y,hne,rfl,rfl⟩ := h
  exact ⟨v++l,q,b,c,x,y,hne,by simp,by simp⟩

theorem Diverge.after (h : Diverge t u) (x y : Tape) : Diverge (t++x) (u++y) := by
  obtain ⟨l,q,b,c,a,d,hne,rfl,rfl⟩ := h
  exact ⟨l,q,b,c,a++x,d++y,hne,by simp,by simp⟩

theorem Follows.at_read {q : Option Wire} {b : Bool} (h : Follows w (t++ask q b :: u)) :
    b = w (record t).length := by
  have he : record (t++ask q b :: u) = record t ++ b :: record u := by
    rw [record_append]; cases q <;> rfl
  unfold Follows at h
  rw [he] at h
  have := h (record t).length (by simp)
  simpa only [List.getElem_append_right le_rfl,Nat.sub_self,List.getElem_cons_zero] using this

theorem Diverge.exclusive (h : Diverge t u) (ht : Follows w t) (hu : Follows w u) : False := by
  obtain ⟨_,_,_,_,_,_,hne,rfl,rfl⟩ := h
  exact hne (ht.at_read.trans hu.at_read.symm)

namespace Causal

theorem fixedTape (t : Tape) : Causal (fixed t) := by
  rintro _ rfl _ rfl; exact .inl rfl

theorem seq (h : Causal L) (k : Causal M) : Causal (follow L M) := by
  rintro _ ⟨t,ht,u,hu,rfl⟩ _ ⟨x,hx,y,hy,rfl⟩
  rcases h t ht x hx with rfl|hne
  · rcases k u hu y hy with rfl|hne
    · exact .inl rfl
    · exact .inr (hne.before _)
  · exact .inr (hne.after _ _)

theorem each {n : ℕ} {f : Fin n → Traces} (h : ∀ i, Causal (f i)) : Causal (chain n f) := by
  induction n with
  | zero => exact fixedTape _
  | succ n ih =>
    rw [chain]
    exact (h 0).seq (ih (fun i => h i.succ))

theorem unique (h : Causal L) (ht : t ∈ L) (hu : u ∈ L) (ht' : Follows w t)
    (hu' : Follows w u) : t = u :=
  (h t ht u hu).resolve_right (fun k => k.exclusive ht' hu')

end Causal
end LinearQFT.Control
