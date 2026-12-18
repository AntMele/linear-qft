import LinearQFT.Assembly.Compose

/-!
A trace records the controller's instructions and the values it read.
The sets below describe these records without mentioning the Kraus
index type. Realizes requires a legal tape for every outcome of the
actual channel, including zero-probability branches.
-/

namespace LinearQFT.Assembly
open Circuit

abbrev Traces := Set Tape

def traceOf {I : Type} (t : I → Tape) : Traces := Set.range t
def fixed (t : Tape) : Traces := {t}
def follow (L M : Traces) : Traces := {t | ∃ u ∈ L, ∃ v ∈ M, u ++ v = t}

def Within (P g : ℕ) (L : Traces) := ∀ t ∈ L, Budget P g t

variable {A B C D I : Type} {L M N : Traces} {P g k : ℕ}

theorem Within.enlarge (h : Within P g L) (hk : g ≤ k) : Within P k L :=
  fun t ht => (h t ht).enlarge hk

theorem Within.one {t : Tape} (h : Budget P g t) : Within P g (fixed t) :=
  by rintro _ rfl; exact h

theorem Within.all {t : I → Tape} (h : ∀ i, Budget P g (t i)) : Within P g (traceOf t) :=
  by rintro _ ⟨i,rfl⟩; exact h i

theorem Within.seq (h : Within P g L) (h' : Within P k M) : Within P (g+k) (follow L M) :=
  by rintro _ ⟨u,hu,v,hv,rfl⟩; exact (h u hu).append (h' v hv)

theorem follow_nil (L : Traces) : follow (fixed []) L = L := by
  ext t
  change (∃ u ∈ fixed [], ∃ v ∈ L, u ++ v = t) ↔ _
  simp [fixed]

variable [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S T R : Set Wire} {x : Frame A} {y : Frame B} {z : Frame C} {w : Frame D}
  {F : Process A B} {G : Process B C}

def Realizes (S T : Set Wire) (x : Frame A) (y : Frame B) (F : Process A B) (L : Traces) :=
  ∃ t, Exec S T x y F t ∧ ∀ o, t o ∈ L

theorem Exec.realizes {t : F.Outcome → Tape} (h : Exec S T x y F t) :
    Realizes S T x y F (traceOf t) := ⟨t,h,fun o => ⟨o,rfl⟩⟩

theorem Exec.fixed {t : Tape} (h : Exec S T x y F (fun _ => t)) :
    Realizes S T x y F (Assembly.fixed t) := ⟨_,h,fun _ => rfl⟩

namespace Realizes

theorem start (h : Realizes S T x y F L) (he : S = R) : Realizes R T x y F L :=
  by subst R; exact h

theorem finish (h : Realizes S T x y F L) (he : T = R) : Realizes S R x y F L :=
  by subst R; exact h

theorem seq (h : Realizes S T x y F L) (h' : Realizes T R y z G M) :
    Realizes S R x z (F.seq G) (follow L M) := by
  obtain ⟨t,ht,hu⟩ := h
  obtain ⟨v,hv,hw⟩ := h'
  exact ⟨_,ht.seq hv,fun o => ⟨_,hu o.1,_,hw o.2,rfl⟩⟩

theorem left (h : Realizes S T x y F L) (z : Frame C) :
    Realizes S T (pair x z) (pair y z) (F.withRef C) L := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨_,ht.left z,hu⟩

theorem right (h : Realizes S T x y F L) (z : Frame C) :
    Realizes S T (pair z x) (pair z y) (F.afterLeft C) L := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨_,ht.right z,hu⟩

theorem view {e : D ≃ B} {f : C ≃ A} (h : Realizes S T x y F L) (he : View e w y)
    (hf : View f z x) : Realizes S T z w (F.coords e f) L := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨_,ht.view he hf,hu⟩

theorem rename {H : Process A B} (h : Realizes S T x y F L) (e : H.Outcome ≃ F.Outcome)
    (he : ∀ i, H.K i = F.K (e i)) : Realizes S T x y H L := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨_,ht.rename e he,fun i => hu (e i)⟩

theorem layout {e : A ≃ B} (he : View e x y) :
    Realizes S S x y (Process.single (perm e)) (fixed []) := (Exec.layout he).fixed

theorem skip (h : Realizes S T x y F (fixed [])) (h' : Realizes T R y z G M) :
    Realizes S R x z (F.seq G) M := by simpa only [follow_nil] using h.seq h'

theorem certified (h : Realizes S T x y F L) (hx : Good S x) (hl : Within P g L) :
    ∃ t, Exec S T x y F t ∧ ∀ o, t o ∈ L ∧ Fits (S ∪ Set.range x) (t o) ∧ Budget P g (t o) := by
  obtain ⟨t,ht,hu⟩ := h
  exact ⟨t,ht,fun o => ⟨hu o,(ht.safe hx).2.2 o,hl _ (hu o)⟩⟩

end Realizes
end LinearQFT.Assembly
