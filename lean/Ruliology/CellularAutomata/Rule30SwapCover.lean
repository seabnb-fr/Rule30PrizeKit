module
/-! Prefix covers for a driven Rule 30 strip.
A pair (k,x) specifies the k low bits x, with arbitrary continuation.
Three extra bits suffice to compute k+1 bits after two ticks. -/
@[expose] public section
namespace Ruliology.CellularAutomata.Rule30SwapCover
abbrev Cover := List (Nat × Nat)

def want (t : Nat) : Nat :=
  let i := t % 49
  if i == 3 || i == 5 then 2
  else if [0,8,11,16,21,26,31,34,39,44].contains i then 1 else 0

def hit (C : Cover) (w y : Nat) : Bool :=
  C.any fun p => Nat.ble p.1 w && Nat.beq (Nat.mod y (Nat.shiftLeft 1 p.1)) p.2

def tick (b x : Nat) : Nat :=
  Nat.xor (Nat.lor (Nat.shiftLeft x 1) b) (Nat.lor x (Nat.shiftRight x 1))

def advance (x : Nat) := tick 1 (tick 0 x)

def valid (t : Nat) (C D : Cover) : Bool :=
  C.all fun p => (0 < p.1) &&
    ((want t != 2 && p.2 % 2 != want t) ||
      (List.range 8).all fun a =>
        hit D (p.1+1) (advance (p.2 + a * 2^p.1)))
end Ruliology.CellularAutomata.Rule30SwapCover
