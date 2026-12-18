import LinearQFT.Compiler.Output
import LinearQFT.Compiler.Dyadic

/-! Diamond error of an adaptive simulation, including imperfect initialization and all failure histories. -/

noncomputable section
namespace LinearQFT.Compiler
open Circuit Matrix Finset

variable {A B C D : Type} [Reg A] [Fintype A] [DecidableEq A] [Reg B] [Fintype B] [DecidableEq B]
  [Reg C] [Fintype C] [DecidableEq C] [Reg D] [Fintype D] [DecidableEq D]
  {S : Bank} {F : Process A B} {G : Process B C} {g k r m : ℕ}

variable {a : Refinement S F} {s : S.Profile} {t : ℕ}

theorem Valid.diamond (ha : Valid a s t g r) (hf : F.TP) :
    (a.output s).DiamondLE F (2*(4^r*S.value s t)) := by
  let L := attenuate F (fun i => 1-a.retained i)
  have he (i : F.Outcome) : a.retained i ≤ 1 := (ha.moment i).total
  have hl : Small L (4^r*S.value s t) :=
    attenuate_small hf (fun i => sub_nonneg.mpr (he i))
      (fun i => (ha.moment i).loss (fun _ => (credit_pos _ _).le))
  have hp := pre_tp (append_iso (A := A) (S.unit s)) ha.physical.tp
  refine close (J := a.failed s) (hp.seq readRight_tp) hf ?_ hl
    (mul_nonneg (by positivity) (credit_pos _ _).le)
  intro X
  have hu : (a.output s).act X - (a.failed s).act X = F.act X - L.act X :=
    (a.common s X ha).trans (split_act he X).symm
  rw [sub_eq_iff_eq_add.mp hu]
  abel

/-- An adaptive target circuit, with a uniform worst-case cost. -/
def Compiled (F : Process A B) (g : ℕ) (δ : ℝ) :=
  ∃ H, Runtime H (fun _ => g) ∧ H.DiamondLE F δ

theorem Compiled.mono {δ η : ℝ} (h : Compiled F g δ)
    (hg : g ≤ k) (he : δ ≤ η) : Compiled F k η := by
  obtain ⟨H,hh,hd⟩ := h
  exact ⟨H,hh.mono (fun _ => hg),hd.mono he⟩

theorem Valid.compile {δ : ℝ} (ha : Valid a s t g r) (hf : F.TP)
    (h : Compiled (Process.single (appendKet A (S.state s))) k δ) :
    Compiled F (k+g+stepPrice*t+width S.W) (δ+2*(4^r*S.value s t)) := by
  obtain ⟨P,hP,hδ⟩ := h
  let J := a.process.seq (readRight B S.W)
  have hJ : Runtime J (fun _ => g+stepPrice*t+width S.W) :=
    (ha.physical.seq (Runtime.read B S.W)).mono (fun i =>
      Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_left stepPrice (Nat.sub_le _ _)) _) _)
  have hm := hδ.seq (Process.DiamondLE.refl J) hP.tp hJ.tp
  have he : ((Process.single (appendKet A (S.state s))).seq J).DiamondLE (a.output s) 0 :=
    Process.DiamondLE.of_eq fun X => by
      rw [Process.seq_act,Process.single_act,Refinement.output,Process.seq_act,
        Refinement.prepared,Process.seq_act,before_act]
  rw [add_zero] at hm
  have hh := (hm.triangle he).triangle (ha.diamond hf)
  rw [add_zero] at hh
  exact ⟨_,(hP.seq hJ).mono (fun _ => by omega),hh⟩

end LinearQFT.Compiler
