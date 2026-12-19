import Boardgames.Games.Core

/-!
This Module contains the formal definition of the game Mensch Ärgere Dich Nicht
-/

namespace Maedn

abbrev Player := Fin 4
abbrev Pos := Fin 56
abbrev Board := Pos → Option Player

def Player.next (p : Player) : Player := p + 1

def pos (n : Nat) : Pos := ⟨n % 56, Nat.mod_lt _ (by decide)⟩
def start (p : Player) : Pos := pos (10 * p.val)
def zielPos (p : Player) (k : Nat) : Pos := pos (40 + 4 * p.val + k)

structure State where
  board : Board
  reserve : Player → Nat
  roll : Option Nat
  turn : Player

def State.init : State :=
  { board := fun _ => none, reserve := fun _ => 4, roll := none, turn := 0 }

inductive Move
  | roll (r : Fin 6)  -- 0 bis 5 stehen für die Augenzahlen 1 bis 6.
  | enter
  | advance (q : Pos)
  | pass
  deriving DecidableEq, Repr


def step (p : Player) (q : Pos) : Option Pos :=
  let n := q.val
  let beforeStart := (10 * p.val + 39) % 40
  let firstGoal := 40 + 4 * p.val
  if n == beforeStart then some (zielPos p 0)
  else if n < 40 then some (pos ((n + 1) % 40))
  else if firstGoal ≤ n && n < firstGoal + 3 then some (pos (n + 1))
  else none

def walkPath (p : Player) : Nat → Pos → Option (List Pos)
  | 0, _ => some []
  | k + 1, q => do
    let next ← step p q
    let rest ← walkPath p k next
    return next :: rest

def walk (p : Player) (n : Nat) (q : Pos) : Option Pos := do
  let path ← walkPath p n q
  return path.getLast?.getD q

def isGoal (q : Pos) : Bool := 40 ≤ q.val

def advanceTarget (s : State) (q : Pos) : Option Pos := do
  let r ← s.roll
  let path ← walkPath s.turn r q
  let t ← path.getLast?
  guard (path.all fun x => !isGoal x || s.board x == none)
  guard (s.board t != some s.turn)
  return t


def State.Candidate (s : State) : Move → Prop
  | .roll _ => s.roll = none
  | .enter => s.roll = some 6 ∧ 0 < s.reserve s.turn ∧ s.board (start s.turn) ≠ some s.turn
  | .advance q => s.board q = some s.turn ∧ (advanceTarget s q).isSome
  | .pass => s.roll ≠ none

def State.rank (s : State) : Move → Nat
  | .roll _ | .enter => 0
  | .advance q =>
    if 0 < s.reserve s.turn ∧ q = start s.turn then 1 else 2
  | .pass => 3

def State.RuleLegal (s : State) (m : Move) : Prop :=
  s.Candidate m ∧ ∀ other, s.Candidate other → s.rank m ≤ s.rank other

def goalCount (b : Board) (p : Player) : Nat :=
  (List.finRange 4).countP fun k => b (zielPos p k.val) == some p

def State.outcome (s : State) : Core.CoreOutcome Player :=
  match (List.finRange 4).find? (fun p => goalCount s.board p == 4) with
  | some p => .win p
  | none => .ongoing


def setCell (b : Board) (q : Pos) (v : Option Player) : Board :=
  fun i => if i = q then v else b i

def State.land (s : State) (b : Board) (t : Pos) : Board × (Player → Nat) :=
  (setCell b t (some s.turn),
   match s.board t with
   | some owner => fun p => if p = owner then s.reserve p + 1 else s.reserve p
   | none => s.reserve)

/--
Bei einer 6 bleibt derselbe Spieler dran.
-/
def State.finish (s : State) (b : Board) (r : Player → Nat) : State :=
  { board := b, reserve := r, roll := none,
    turn := if s.roll = some 6 then s.turn else s.turn.next }

def State.apply (s : State) : Move → State
  | .roll r => { s with roll := some (r.val + 1) }
  -- In dieser Variante beendet Passen auch bei einer Sechs den Zug.
  | .pass => { s with roll := none, turn := s.turn.next }
  | .enter =>
    let (b, r) := s.land s.board (start s.turn)
    s.finish b (fun p => if p = s.turn then r p - 1 else r p)
  | .advance q =>
    match advanceTarget s q with
    | some t =>
      let (b, r) := s.land (setCell s.board q none) t
      s.finish b r
    | none => s

instance : Core.Game State Move Player where
  init := State.init
  toMove := State.turn
  moveLegal := State.RuleLegal
  apply := State.apply
  outcome := State.outcome

abbrev State.Legal (s : State) (m : Move) := Core.Game.Legal s m

instance (s : State) (m : Move) : Decidable (s.Candidate m) := by
  cases m <;> unfold State.Candidate <;> infer_instance

def allMoves : List Move :=
  (List.finRange 6).map Move.roll ++ [.enter] ++ (List.finRange 56).map Move.advance ++ [.pass]

def State.candidates (s : State) : List Move :=
  allMoves.filter fun m => decide (s.Candidate m)

def State.legalMoves (s : State) : List Move :=
  if s.outcome = .ongoing then
    let moves := s.candidates
    moves.filter fun m => moves.all fun other => decide (s.rank m ≤ s.rank other)
  else []

instance : Core.MoveGenerator State Move where
  legalMoves := State.legalMoves

end Maedn
