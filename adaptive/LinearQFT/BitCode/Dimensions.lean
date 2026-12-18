import LinearQFT.BitCode.CountDown
import LinearQFT.Expanders.Family
import LinearQFT.External.Expanders

/-! The first machine computes the exact numbers of columns and rows, including the case p = 0. -/

noncomputable section
namespace LinearQFT.BitCode
open BitMachine

namespace Counter
open Block Expanders Decoder

def dims (a : ℕ) : Block Unit Unit :=
  (put .first (fun _ => true) id).seq
    ((put .second (fun _ => true) id).seq
      ((addZeros .first a).seq ((addZeros .second (a-2)).seq countDown)))

def work (a p : ℕ) := 1+(1+((a+1)+((a-2+1)+((p+1)*(4*bits p+7)))))

theorem powers (a p : ℕ) :
    ((dims a).machine ()).Returns (arguments p 0 0 0)
      (2^(a+p*2)) (2^(a-2+p*2)) (work a p) := by
  let z := encode 0
  let f := zeros a ++ [true]
  let g := zeros (a-2) ++ [true]
  obtain ⟨j,w,hh⟩ := count_down z z z p (encode p) f g (val_encode _)
  rw [encode_length] at hh
  have he : (addZeros .second (a-2)).Runs ()
      (deck (encode p) z z z f [true] []) ()
      (deck (encode p) z z z f g []) (a-2+1) := by
    simpa [g] using prepend (t := .second) (by decide) (a-2) ()
      (s := deck (encode p) z z z f [true] []) rfl
  have hf : (addZeros .first a).Runs () (deck (encode p) z z z [true] [true] []) ()
      (deck (encode p) z z z f [true] []) (a+1) := by
    simpa [f] using prepend (t := .first) (by decide) a ()
      (s := deck (encode p) z z z [true] [true] []) rfl
  have hg : (put .second (fun _ => true) id).Runs () (deck (encode p) z z z [true] [] []) ()
      (deck (encode p) z z z [true] [true] []) 1 := by
    simpa using write .second (fun _ => true) id () (deck (encode p) z z z [true] [] [])
  have hk : (put .first (fun _ => true) id).Runs () (deck (encode p) z z z [] [] []) ()
      (deck (encode p) z z z [true] [] []) 1 := by
    simpa using write .first (fun _ => true) id () (deck (encode p) z z z [] [] [])
  rw [init]
  refine (dims a).returns () (hk.seq (hg.seq (hf.seq (he.seq hh)))) ?_ ?_
  · rw [get_first,encode_two,add_comm a,zeros_add,List.append_assoc]
  · rw [get_second,encode_two,add_comm (a-2),zeros_add,List.append_assoc]

theorem work_bound (a p : ℕ) :
    work a p ≤ polyCost 16 2 (2^(a+p*2)) := by
  have hi : bits p ≤ p+1 := bits_le (Nat.succ_pos _) ((Nat.lt_two_pow_self).trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ p)))
  have hb : a+p*2+1 ≤ bits (2^(a+p*2)+2) := by
    rw [← bits_two]; exact bits_mono (by omega)
  calc
    _ ≤ 1+(1+((a+1)+((a+1)+((p+1)*(4*(p+1)+7))))) := by unfold work; gcongr; omega
    _ ≤ 16*(a+p*2+1)^2 := by nlinarith
    _ ≤ _ := by unfold polyCost; gcongr

theorem correct (K : Seed) (p : ℕ) :
    ((dims (96*K.r)).machine ()).Returns (arguments p 0 0 0)
      (K.family.size p) (K.family.checks p) (polyCost 16 2 (K.family.size p)) := by
  change ((dims (96*K.r)).machine ()).Returns _ (count p K.r) (rows p K.r)
    (polyCost 16 2 (count p K.r))
  rw [count_power,rows_power p K.positive]
  obtain ⟨t,ht,he⟩ := powers (96*K.r) p
  exact ⟨t,ht.trans (work_bound _ _),he⟩

end Counter

end LinearQFT.BitCode
