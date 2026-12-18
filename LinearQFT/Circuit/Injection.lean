import LinearQFT.Circuit.Measurements

/-! Gate and space bounds for the actual inputs to Figure 2. -/

noncomputable section
namespace LinearQFT.Circuit
open Inject Matrix Resource

variable {P p a : ℕ} {A B : Type} [Reg A] [Fintype A] [DecidableEq A]
  [Reg B] [Fintype B] [DecidableEq B]

theorem couple_cost (h3 : 3 ≤ P) (hp : p ≤ P) {f g : A → Word p} (h : Addends f g) :
    Program P (coupleUse f g) (94*p+2) (width A+3*p+1) 0 := by
  have hc := (Program.coherent (interaction_cost h3 h)).pre
    (Program.discard A (Pair p))
  have hd (o : Pair p) := Program.coherent (correction_cost hp h o)
  exact (hc.post (V := fun o => diagonal (correction f g o)) hd).mono
    (by simp only [Pair,width_prod,width_word]; omega)
    (by simp only [Pair,width_prod,width_word]; omega) le_rfl

theorem block_cost (h3 : 3 ≤ P) (hp : p ≤ P) (ha : a ≤ p) :
    Program P (blockUse a p) (144*p+3) (a+4*p+1) 0 := by
  have hi := (Program.append (A := Word a) (plus_cost (P := P) a)).left (Pair p)
  rw [Process.single_ref] at hi
  have hc := hi.pre (couple_cost h3 hp (block_addends p a))
  have ht := Program.transfer_cost h3 (ha.trans hp)
  exact (hc.joint ht).mono (by simp only [width_word]; omega)
    (by simp only [Pair,width_prod,width_word]; omega) le_rfl

/-- A common budget for the two kinds of consumer. The live space
includes the two p-qubit resource halves. -/
def Fits (P : ℕ) (s : Slot p A) :=
  Program P s.use (150*p) (width A+5*p) 0

def AllFit (P : ℕ) (l : List (Slot p A)) := ∀ s ∈ l, Fits P s

namespace Fits

theorem block (h3 : 3 ≤ P) (hp : p ≤ P) (h1 : 0 < p) (ha : a ≤ p) :
    Fits P (blockSlot a p) :=
  (block_cost h3 hp ha).mono (by omega) (by rw [width_word]; omega) le_rfl

theorem adjacent {b : ℕ} (h3 : 3 ≤ P) (hp : 2*b ≤ P) (h1 : 0 < b) (q : ℕ) :
    Fits P (adjacentSlot b q) :=
  (couple_cost h3 hp (adjacent_addends b q)).mono (by omega) (by omega) le_rfl

variable {s : Slot p A}

theorem coords (hs : Fits P s) {e : B ≃ A} (he : Wiring e) : Fits P (s.coords e) :=
  (Program.view hs he (he.prod (Wiring.refl _))).mono le_rfl (by rw [eq_width e]) le_rfl

theorem right (hs : Fits P s) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Fits P (s.right B) :=
  ((Program.right hs B).view (Wiring.refl _) (Wiring.assoc _ _ _)).mono le_rfl
    (by rw [width_prod]; omega) le_rfl

theorem left (hs : Fits P s) (B : Type) [Reg B] [Fintype B] [DecidableEq B] :
    Fits P (s.left B) := (hs.right _).coords (Wiring.comm _ _)

end Fits

namespace AllFit

variable {l : List (Slot p A)}

theorem map {f : Slot p A → Slot p B} (h : AllFit P l) (hf : ∀ s, Fits P s → Fits P (f s)) :
    AllFit P (l.map f) := by
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact hf _ (h s hs)

theorem cons {s : Slot p A} (hs : Fits P s) (h : AllFit P l) : AllFit P (s :: l) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|ht
  · exact hs
  · exact h _ ht

theorem take (h : AllFit P l) (k : ℕ) : AllFit P (l.take k) :=
  fun _ ht => h _ (List.mem_of_mem_take ht)

theorem drop (h : AllFit P l) (k : ℕ) : AllFit P (l.drop k) :=
  fun _ ht => h _ (List.mem_of_mem_drop ht)

theorem schedule {b n L : ℕ} (s : Blocks.Layout b n L) (h3 : 3 ≤ P) (hp : 2*b ≤ P) :
    AllFit P s.schedule := by
  induction s with
  | @last a ha hab =>
    rw [Blocks.Layout.schedule]
    exact cons (Fits.block h3 hp (by omega) (by omega)) (fun _ h => by simp at h)
  | @more q L hb t ih =>
    rw [Blocks.Layout.schedule]
    refine map (cons ?_ (cons ?_ ?_)) (fun s hs => hs.coords (Wiring.join _ _).symm)
    · exact (Fits.block h3 hp (by omega) (by omega)).left _
    · exact Fits.adjacent h3 hp hb q
    · exact ih.map fun _ hs => hs.right _

end AllFit
end LinearQFT.Circuit
