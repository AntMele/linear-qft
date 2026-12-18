import LinearQFT.Assembly.Program

/-!
A concrete fixed-width encoding for every emitted operation. A packet
uses a three-bit opcode, two four-bit register tags, two index fields,
two bit positions, and a one-bit measurement or coin result. For a
rotation the unused second address carries the exponent and numerator.
-/

namespace LinearQFT.Assembly
open Circuit

def Register.tag : Register → BitVec 4
  | .data => 0
  | .transfer => 1
  | .padding => 2
  | .carry => 3
  | .payload _ false => 4
  | .payload _ true => 5
  | .check false _ false => 6
  | .check false _ true => 7
  | .check true _ false => 8
  | .check true _ true => 9

def Register.parse (tag : BitVec 4) (i : ℕ) : Register :=
  match tag.toNat with
  | 0 => .data
  | 1 => .transfer
  | 2 => .padding
  | 3 => .carry
  | 4 => .payload i false
  | 5 => .payload i true
  | 6 => .check false i false
  | 7 => .check false i true
  | 8 => .check true i false
  | _ => .check true i true

theorem Register.parse_tag (r : Register) : parse r.tag r.index = r := by
  cases r with
  | payload i b => cases b <;> rfl
  | check b i t => cases b <;> cases t <;> rfl
  | _ => rfl

structure Address (w : ℕ) where
  tag : BitVec 4
  index : BitVec w
  pos : BitVec w
deriving DecidableEq, Repr

structure Packet (w : ℕ) where
  opcode : BitVec 3
  first : Address w
  second : Address w
  result : Bool
deriving DecidableEq, Repr

def encodeWire (w : ℕ) (u : Wire) : Address w :=
  ⟨u.reg.tag,BitVec.ofNat w u.reg.index,BitVec.ofNat w u.bit⟩

def Address.decode {w : ℕ} (a : Address w) : Wire :=
  ⟨Register.parse a.tag a.index.toNat,a.pos.toNat⟩

def blank (w : ℕ) : Address w := ⟨0,0,0⟩

def encode (w : ℕ) : Pulse → Packet w
  | .H i => ⟨0,encodeWire w i,blank w,false⟩
  | .X i => ⟨1,encodeWire w i,blank w,false⟩
  | .rotate i p z => ⟨2,encodeWire w i,⟨0,BitVec.ofNat w p,BitVec.ofNat w z⟩,false⟩
  | .cx i j => ⟨3,encodeWire w i,encodeWire w j,false⟩
  | .reset i => ⟨4,encodeWire w i,blank w,false⟩
  | .read i b => ⟨5,encodeWire w i,blank w,b⟩
  | .coin b => ⟨6,blank w,blank w,b⟩

def Packet.decode {w : ℕ} (a : Packet w) : Pulse :=
  match a.opcode.toNat with
  | 0 => .H a.first.decode
  | 1 => .X a.first.decode
  | 2 => .rotate a.first.decode a.second.index.toNat a.second.pos.toNat
  | 3 => .cx a.first.decode a.second.decode
  | 4 => .reset a.first.decode
  | 5 => .read a.first.decode a.result
  | _ => .coin a.result

def packetBits (w : ℕ) := 3+2*(4+2*w)+1

variable {w p m n h : ℕ} {u : Wire} {S : Set Wire} {t : Tape}

theorem address_correct (hu : Short n u) (hn : bits n ≤ w) :
    (encodeWire w u).decode = u := by
  have hn' := (bits_fit n).trans_le (Nat.pow_le_pow_right (by decide) hn)
  simp [Address.decode,encodeWire,Nat.mod_eq_of_lt (hu.1.trans_lt hn'),
    Nat.mod_eq_of_lt (hu.2.trans_lt hn'),Register.parse_tag]

theorem encode_correct (hc : ∀ i ∈ S, Short n i) (hn : bits n ≤ w) (g : Pulse)
    (hg : g.fits S) (hp : g.precision ≤ w) : (encode w g).decode = g := by
  have hw (i : Wire) (hi : i ∈ S) := address_correct (hc i hi) hn
  cases g with
  | H i => exact congrArg Pulse.H (hw _ hg)
  | X i => exact congrArg Pulse.X (hw _ hg)
  | cx i j => exact congrArg₂ Pulse.cx (hw _ hg.1) (hw _ hg.2.1)
  | reset i => exact congrArg Pulse.reset (hw _ hg)
  | read i b => exact congrArg (fun u => Pulse.read u b) (hw _ hg)
  | coin b => rfl
  | rotate i p z =>
    change p ≤ w at hp
    change Pulse.rotate (encodeWire w i).decode (BitVec.ofNat w p).toNat
      (BitVec.ofNat w z).toNat = Pulse.rotate i p z
    have hz : z < 2^w := hg.2.trans_le (Nat.pow_le_pow_right (by decide) hp)
    rw [hw _ hg.1,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hz,
      Nat.mod_eq_of_lt (hp.trans_lt Nat.lt_two_pow_self)]

theorem encoding_roundtrip (hc : ∀ i ∈ S, Short n i) (hn : bits n ≤ w)
    (ht : Fits S t) (hp : Precision w t) : (t.map (encode w)).map Packet.decode = t := by
  rw [List.map_map]
  exact List.map_congr_left (g := id) (fun g hg => encode_correct hc hn g (ht g hg) (hp g hg))
    |>.trans (List.map_id _)

end LinearQFT.Assembly
