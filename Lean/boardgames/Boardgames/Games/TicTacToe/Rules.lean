import Boardgames.Games.Core

/-!
This Module contains the formal definition of the game TicTacToe
-/

namespace TicTacToe

inductive Player | X | O
  deriving DecidableEq, Repr

def Player.other : Player → Player
  | .X => .O
  | .O => .X

abbrev Board := Fin 9 → Option Player

structure State where
  board : Board
  turn  : Player

def State.init : State := { board := fun _ => none, turn := .X }

def lines : List (Fin 9 × Fin 9 × Fin 9) :=
  [(0,1,2), (3,4,5), (6,7,8),  -- Zeilen
   (0,3,6), (1,4,7), (2,5,8),  -- Spalten
   (0,4,8), (2,4,6)]           -- Diagonalen

def hasLine (b : Board) (p : Player) : Bool :=
  lines.any fun (i, j, k) => decide (b i = some p ∧ b j = some p ∧ b k = some p)

def full (b : Board) : Bool :=
  decide (∀ i : Fin 9, (b i).isSome = true)

abbrev Outcome := Core.CoreOutcome Player

def State.outcome (s : State) : Outcome :=
  if hasLine s.board .X then .win .X
  else if hasLine s.board .O then .win .O
  else if full s.board then .draw
  else .ongoing

/--
Berechnet Nachfolgezustand
-/
def State.apply (s : State) (i : Fin 9) : State :=
  { board := fun j => if j = i then some s.turn else s.board j
    turn := s.turn.other }

instance : Core.Game State (Fin 9) Player where
  init := State.init
  toMove := State.turn
  moveLegal s i := s.board i = none
  apply := State.apply
  outcome := State.outcome

abbrev State.Legal (s : State) (i : Fin 9) := Core.Game.Legal s i
abbrev Reachable (s : State) := Core.Reachable s
abbrev Run (s : State) (tr : List (Fin 9)) := Core.Run s tr

/-! ## 3. Züge aufzählen -/

def State.legalMoves (s : State) : List (Fin 9) :=
  if s.outcome = .ongoing then
    (List.finRange 9).filter fun i => (s.board i).isNone
  else []

instance : Core.MoveGenerator State (Fin 9) where
  legalMoves := State.legalMoves

end TicTacToe
