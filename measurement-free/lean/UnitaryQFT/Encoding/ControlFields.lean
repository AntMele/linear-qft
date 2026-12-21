import UnitaryQFT.Encoding.ControlIndex

noncomputable section
namespace UnitaryQFT.Encoding.Sparse
open LinearQFT LinearQFT.Circuit Finset Matrix Batch
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {J K O : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [Fintype O] [DecidableEq O] {a s j n k c : ℕ}

abbrev ControlInput (J O K : Type) [Fintype J] [Fintype O] [Fintype K] (a n k s : ℕ) :=
  PanelInput a n k (rawBits J O K s)

def fieldsIn (O : Type) [Fintype O] [DecidableEq O] (s : ℕ)
    (e : Cell J J K ↪ Fin n × Fin k) (v : ControlInput J O K a n k s) : Fields J K :=
  let f := columns e v.1.2.2
  (fun i => f (.inl i), fun i => f (.inr (.inr (.inl i))),
    fun i => f (.inr (.inr (.inr i))),
    selectBits (oneHot s v.1.2.1,(splitRawShift J O K s v.2).2.2))

def indexCost (a s l : ℕ) := 112*2^a+s*56 + l*(s*107+5)

theorem fields_cost (e : Cell J J K ↪ Fin n × Fin k) :
    Computes (fieldsIn (a:=a) O s e) (indexCost a s (Fintype.card K)) := by
  let X := ControlInput J O K a n k s
  have hw : Projection (fun v : X => (splitRawShift J O K s v.2).2.2) := by
    have hr : Projection (fun v : Word (rawBits J O K s) => splitRawShift J O K s v) :=
      fun i => .inr (splitRawShift_wiring J O K s i)
    exact Projection.snd.comp (Projection.snd.comp (hr.comp Projection.snd))
  have hj : Projection (fun v : X => v.1.2.1) :=
    fun i => .inr ⟨.inl (.inr (.inl i)),fun _ => rfl⟩
  have hh := (((oneHot_cost a s).pre hj).pair (Computes.proj hw)).seq (selectBits_cost s)
  have hc : Projection (fun v : X => columns e v.1.2.2) :=
    (columns_proj e).comp (Projection.snd.comp (Projection.snd.comp Projection.fst))
  have hl := Computes.proj (f:=fun v : X => fun i => columns e v.1.2.2 (.inl i))
    (fun p => hc (.inl p.1,p.2))
  have hu := Computes.proj (f:=fun v : X => fun i => columns e v.1.2.2 (.inr (.inr (.inl i))))
    (fun p => hc (.inr (.inr (.inl p.1)),p.2))
  have hi := Computes.proj (f:=fun v : X => fun i => columns e v.1.2.2 (.inr (.inr (.inr i))))
    (fun p => hc (.inr (.inr (.inr p.1)),p.2))
  exact (hl.pair (hu.pair (hi.pair hh))).mono (by unfold indexCost; omega)

end UnitaryQFT.Encoding.Sparse
