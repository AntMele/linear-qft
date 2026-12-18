import LinearQFT.Assembly.Adder

/-! Accounting for concatenation and loops in an instruction generator. -/

namespace LinearQFT.Assembly

structure Budget (P g : ℕ) (t : Tape) : Prop where
  length : t.length ≤ g
  precision : Precision P t

namespace Budget
variable {P g a b : ℕ} {t u : Tape} {I : Type}

theorem nil : Budget P 0 [] := ⟨le_rfl,by simp [Precision]⟩

theorem single {w : Pulse} (hw : w.precision ≤ P) : Budget P 1 [w] :=
  ⟨le_rfl,by simpa [Precision]⟩

theorem enlarge (h : Budget P g t) (ha : g ≤ a) : Budget P a t :=
  ⟨h.length.trans ha,h.precision⟩

theorem tape (h : Budget P g t) (ht : t = u) : Budget P g u := ht ▸ h

theorem append (ht : Budget P a t) (hu : Budget P b u) : Budget P (a+b) (t ++ u) :=
  ⟨by rw [List.length_append]; exact Nat.add_le_add ht.length hu.length,
    (precision_append ..).mpr ⟨ht.precision,hu.precision⟩⟩

theorem loop {f : I → Tape} {l : List I} (h : ∀ i ∈ l, Budget P g (f i)) :
    Budget P (l.length*g) (l.flatMap f) := by
  induction l with
  | nil => simpa using (nil (P := P))
  | cons i l ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.flatMap_cons]
    exact (h i (by simp)).append (ih (fun j hj => h j (by simp [hj])))

theorem each {f : I → Pulse} {l : List I} (h : ∀ i ∈ l, (f i).precision ≤ P) :
    Budget P l.length (l.map f) := by
  refine ⟨by simp,?_⟩
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  exact h i hi

theorem clear (x : I → Wire) (l : List I) : Budget P l.length (Assembly.clear x l) :=
  each fun _ _ => Nat.zero_le _

theorem add (x y : Span) (p : ℕ) (hp : 3 ≤ P) : Budget P (42*p+1) (Assembly.add p x y) :=
  ⟨by simp,add_precision p x y hp⟩

theorem sub (x y : Span) (p : ℕ) (hp : 3 ≤ P) : Budget P (42*p+1) (Assembly.sub p x y) :=
  ⟨by simp,sub_precision p x y hp⟩

end Budget
end LinearQFT.Assembly
