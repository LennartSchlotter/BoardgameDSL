import Boardgames.Games.Core
import Mathlib.Tactic.Push

/-!
This Module contains the formal definition of the game Mühle
-/

namespace Mühle

abbrev Pos := Fin 24

/--
val / 8 => Der Ring  (0,1,2)
val % 8 => Die Position im Ring (0-7)

Definitionen von Nachbarschaft
- Selber Ring: direkt nebeneinander
- Selbe Achse, mit ungeradem Index, benachbarte Ringe
-/
def adjacent (a b : Pos) : Bool :=
  let (ra, ka, rb, kb) := (a.val / 8, a.val % 8, b.val / 8, b.val % 8)
  (ra == rb && ((ka + 1) % 8 == kb || (kb + 1) % 8 == ka)) ||
  (ka == kb && ka % 2 == 1 && (ra + 1 == rb || rb + 1 == ra))

/--
Alle 16 dreierreihen plus 4 Verbindungsachsen
-/
def mills : List (Pos × Pos × Pos) :=
  [(0,1,2),(2,3,4),(4,5,6),(6,7,0), (8,9,10),(10,11,12),(12,13,14),(14,15,8),
   (16,17,18),(18,19,20),(20,21,22),(22,23,16), (1,9,17),(3,11,19),(5,13,21),(7,15,23)]

inductive Player | white | black  deriving DecidableEq, Repr

def Player.other : Player → Player
  | .white => .black
  | .black => .white

inductive Move
  | place (q : Pos)
  | slide (a b : Pos)
  | jump (a b : Pos)
  | remove (q : Pos)
  deriving DecidableEq, Repr

abbrev Outcome := Core.CoreOutcome Player

structure State where
  board : Pos → Option Player
  hand : Player → Nat
  turn : Player
  mustRemove : Bool

def onBoardCount (board : Pos → Option Player) (p : Player) : Nat :=
  (List.finRange 24).countP (fun i => board i == some p)

def inMill (board : Pos → Option Player) (q : Pos) : Bool :=
  match board q with
  | none => false
  | some p =>
    mills.any fun (x, y, z) =>
      (q == x || q == y || q == z) &&
      board x == some p && board y == some p && board z == some p

def State.RuleLegal (s : State) : Move → Prop
  | .place q =>
      s.mustRemove = false ∧
      0 < s.hand s.turn ∧
      s.board q = none
  | .slide a b =>
      s.mustRemove = false ∧
      s.hand s.turn = 0 ∧
      onBoardCount s.board s.turn > 3 ∧
      s.board a = some s.turn ∧
      s.board b = none ∧
      adjacent a b = true
  | .jump a b =>
      s.mustRemove = false ∧
      s.hand s.turn = 0 ∧
      onBoardCount s.board s.turn = 3 ∧
      s.board a = some s.turn ∧
      s.board b = none
  | .remove q =>
      s.mustRemove = true ∧
      s.board q = some s.turn.other ∧
      (inMill s.board q = false ∨
        ∀ r, s.board r = some s.turn.other → inMill s.board r = true)

def State.outcome (s : State) : Outcome :=
  let wHand := s.hand .white
  let bHand := s.hand .black
  let wBoard := onBoardCount s.board .white
  let bBoard := onBoardCount s.board .black
  if wHand == 0 && wBoard < 3 then .win .black
  else if bHand == 0 && bBoard < 3 then .win .white
  else .ongoing

def setCell (b : Pos → Option Player) (q : Pos) (v : Option Player) : Pos → Option Player :=
  fun j => if j = q then v else b j

theorem setCell_same (b : Pos → Option Player) (q : Pos) (v : Option Player) :
    setCell b q v q = v := by simp [setCell]

theorem setCell_other (b : Pos → Option Player) (q j : Pos) (v : Option Player)
    (h : j ≠ q) : setCell b q v j = b j := by simp [setCell, h]

/--
Initialisierung
-/
def State.init : State :=
  { board := fun _ => none, hand := fun _ => 9, turn := .white, mustRemove := false }

/--
Logik für afterMove
Mühle gebildet -> derselbe Spieler muss entfernen, sonst ist der Gegner dran.
-/
def State.afterMove (s : State) (board' : Pos → Option Player)
    (hand' : Player → Nat) (dest : Pos) : State :=
  if inMill board' dest then
    { board := board', hand := hand', turn := s.turn, mustRemove := true }
  else
    { board := board', hand := hand', turn := s.turn.other, mustRemove := false }

/--
Ausführung
-/
def State.apply (s : State) : Move → State
  | .place q =>
      s.afterMove (setCell s.board q (some s.turn))
        (fun p => if p = s.turn then s.hand p - 1 else s.hand p) q
  | .slide a b | .jump a b =>
      s.afterMove (setCell (setCell s.board a none) b (some s.turn)) s.hand b
  | .remove q =>
      { board := setCell s.board q none, hand := s.hand,
        turn := s.turn.other, mustRemove := false }

instance : Core.Game State Move Player where
  init := State.init
  toMove := State.turn
  moveLegal := State.RuleLegal
  apply := State.apply
  outcome := State.outcome

abbrev State.Legal (s : State) (m : Move) := Core.Game.Legal s m

def allPositions : List Pos := List.finRange 24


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


/--
Disjunktheit der Regeln
Zwei verschiedene Zugarten können in demselben Zustand s nie gleichzeitig erlaubt sein
Die Paare widersprechen sich jeweils in s.mustRemove, s.hand s.turn oder onBoardCount s.board s.turn
-/
theorem ruleLegal_same_kind {s : State} {m₁ m₂ : Move} (h₁ : s.RuleLegal m₁) (h₂ : s.RuleLegal m₂) :
    m₁.ctorIdx = m₂.ctorIdx := by
  cases m₁ <;> cases m₂ <;> simp only [State.RuleLegal] at h₁ h₂
  · rfl
  · rcases h₁ with ⟨_, hh1, _⟩; rcases h₂ with ⟨_, hh2, _⟩; omega
  · rcases h₁ with ⟨_, hh1, _⟩; rcases h₂ with ⟨_, hh2, _⟩; omega
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rcases h₁ with ⟨_, hh1, _⟩; rcases h₂ with ⟨_, hh2, _⟩; omega
  · rfl
  · rcases h₁ with ⟨_, _, hc1, _⟩; rcases h₂ with ⟨_, _, hc2, _⟩; omega
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rcases h₁ with ⟨_, hh1, _⟩; rcases h₂ with ⟨_, hh2, _⟩; omega
  · rcases h₁ with ⟨_, _, hc1, _⟩; rcases h₂ with ⟨_, _, hc2, _⟩; omega
  · rfl
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rcases h₁ with ⟨hr1, _, _⟩; rcases h₂ with ⟨hr2, _, _⟩; simp_all
  · rfl

