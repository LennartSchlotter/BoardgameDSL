import Boardgames.Games.Core

/-!
This Module contains the formal definition of the game Mühle
-/

namespace Mühle


inductive Player | white | black
  deriving DecidableEq, Repr

def Player.other : Player → Player
  | .white => .black
  | .black => .white

-- Drei Ringe mit je acht Feldern, im Uhrzeigersinn ab der linken oberen Ecke.
abbrev Pos := Fin 24
abbrev Board := Pos → Option Player

def allPositions : List Pos := List.finRange 24

def adjacent (a b : Pos) : Bool :=
  let ra := a.val / 8
  let rb := b.val / 8
  let i := a.val % 8
  let j := b.val % 8
  -- Auf einem Ring sind auch die Felder 7 und 0 benachbart.
  let along := ra == rb && ((i + 1) % 8 == j || (j + 1) % 8 == i)
  -- Nur die Seitenmitten verbinden zwei benachbarte Ringe.
  let across := i == j && i % 2 == 1 && (ra + 1 == rb || rb + 1 == ra)
  along || across

/-
Alle 16 dreierreihen plus 4 Verbindungsachsen
-/
def mills : List (Pos × Pos × Pos) :=
  [(0,1,2), (2,3,4), (4,5,6), (6,7,0),
   (8,9,10), (10,11,12), (12,13,14), (14,15,8),
   (16,17,18), (18,19,20), (20,21,22), (22,23,16),
   (1,9,17), (3,11,19), (5,13,21), (7,15,23)]

/-- Liegt q in einer vollständigen Mühle von p? -/
def inMill (b : Board) (p : Player) (q : Pos) : Bool :=
  mills.any fun (x, y, z) =>
    (q == x || q == y || q == z) &&
    b x == some p && b y == some p && b z == some p

def onBoardCount (b : Board) (p : Player) : Nat :=
  allPositions.countP fun q => b q == some p

structure State where
  board : Board
  hand : Player → Nat
  turn : Player
  mustRemove : Bool

def State.init : State :=
  { board := fun _ => none, hand := fun _ => 9, turn := .white, mustRemove := false }


inductive Move
  | place (q : Pos)
  | slide (a b : Pos)
  | jump (a b : Pos)
  | remove (q : Pos)
  deriving DecidableEq, Repr

inductive Kind | place | slide | jump | remove
  deriving DecidableEq, Repr

def Move.kind : Move → Kind
  | .place _ => .place
  | .slide _ _ => .slide
  | .jump _ _ => .jump
  | .remove _ => .remove

/-- Nach einer Mühle hat das Entfernen Vorrang, auch während der Setzphase. -/
def State.phase (s : State) : Option Kind :=
  if s.mustRemove then some .remove
  else if s.hand s.turn > 0 then some .place
  else match onBoardCount s.board s.turn with
    | 0 | 1 | 2 => none
    | 3 => some .jump
    | _ => some .slide

/-- Ein Stein in einer Mühle ist geschützt, solange ein anderer frei steht. -/
def State.CanRemove (s : State) (q : Pos) : Prop :=
  s.board q = some s.turn.other ∧
  (inMill s.board s.turn.other q = false ∨
    ∀ r, s.board r = some s.turn.other → inMill s.board s.turn.other r = true)

def State.ValidFields (s : State) : Move → Prop
  | .place q => s.board q = none
  | .slide a b => s.board a = some s.turn ∧ s.board b = none ∧ adjacent a b = true
  | .jump a b => s.board a = some s.turn ∧ s.board b = none
  | .remove q => s.CanRemove q

def State.RuleLegal (s : State) (m : Move) : Prop :=
  s.phase = some m.kind ∧ s.ValidFields m

def State.outcome (s : State) : Core.CoreOutcome Player :=
  if s.hand .white == 0 && onBoardCount s.board .white < 3 then .win .black
  else if s.hand .black == 0 && onBoardCount s.board .black < 3 then .win .white
  else .ongoing

def setCell (b : Board) (q : Pos) (v : Option Player) : Board :=
  fun i => if i = q then v else b i

def State.finish (s : State) (q : Pos) : State :=
  if inMill s.board s.turn q then
    { s with mustRemove := true }
  else
    { s with turn := s.turn.other, mustRemove := false }

/--
Ausführung
-/
def State.apply (s : State) : Move → State
  | .place q =>
    let board := setCell s.board q (some s.turn)
    let hand := fun p => if p = s.turn then s.hand p - 1 else s.hand p
    { s with board, hand }.finish q
  | .slide a b | .jump a b =>
    let board := setCell (setCell s.board a none) b (some s.turn)
    { s with board }.finish b
  | .remove q =>
    { s with board := setCell s.board q none, turn := s.turn.other, mustRemove := false }

instance : Core.Game State Move Player where
  init := State.init
  toMove := State.turn
  moveLegal := State.RuleLegal
  apply := State.apply
  outcome := State.outcome

abbrev State.Legal (s : State) (m : Move) := Core.Game.Legal s m


instance (s : State) (m : Move) : Decidable (s.ValidFields m) := by
  cases m <;> simp only [State.ValidFields, State.CanRemove] <;> infer_instance

/--
Statische Datentests
-/
-- Es gibt 16 Mühlen
example : mills.length = 16 := by decide

-- Jede der 24 Positionen liegt in genau 2 Mühlen
example : (List.finRange 24).all (fun q =>
    (mills.filter fun (x, y, z) => q == x || q == y || q == z).length == 2) = true := by
  decide

-- Nachbarschaft ist symmetrisch
theorem adjacent_symm : ∀ (a b : Pos), adjacent a b = adjacent b a := by
  decide
def candidates : Option Kind → List Move
  | none => []
  | some .place => allPositions.map Move.place
  | some .slide => allPositions.flatMap fun a => allPositions.map (Move.slide a)
  | some .jump => allPositions.flatMap fun a => allPositions.map (Move.jump a)
  | some .remove => allPositions.map Move.remove

def State.legalMoves (s : State) : List Move :=
  if s.outcome = .ongoing then
    (candidates s.phase).filter fun m => decide (s.ValidFields m)
  else []

instance : Core.MoveGenerator State Move where
  legalMoves := State.legalMoves

end Mühle
