/-!
This Module contains the formal definition of the game Mensch Ärgere Dich Nicht
-/

namespace Maedn

abbrev Player := Fin 4
abbrev Pos := Fin 56
def pos (n : Nat) : Pos := ⟨n % 56, Nat.mod_lt _ (by decide)⟩

def start    (p : Player) : Pos := pos (10 * p.val)
def zielPos  (p : Player) (k : Nat) : Pos := pos (40 + 4 * p.val + k)

def step (p : Player) (q : Pos) : Option Pos :=
  let n := q.val
  if n < 40 then
    if n == (10 * p.val + 39) % 40 then some (zielPos p 0) else some (pos ((n + 1) % 40))
  else if n == 40 + 4 * p.val + 3 then none
  else if 40 + 4 * p.val ≤ n && n < 40 + 4 * p.val + 3 then some (pos (n + 1))
  else none

def walk (p : Player) : Nat → Pos → Option Pos
  | 0,     q => some q
  | k + 1, q => (step p q).bind (walk p k)

example : ∀ p : Player, walk p 43 (start p) = some (zielPos p 3) := by decide
example : ∀ p : Player, walk p 44 (start p) = none := by decide

structure State where
  board : Pos → Option Player
  reserve  : Player → Nat
  roll  : Option Nat
  turn  : Player

inductive Move | roll (r : Fin 6) | enter | advance (q : Pos) | pass
inductive Outcome (P : Type) | ongoing | win (p : P) | draw
  deriving DecidableEq, Repr

def isGoal (x : Pos) : Bool := 40 ≤ x.val

def walkPath (p: Player) : Nat → Pos → Option (List Pos)
  | 0, _ => some []
  | k + 1, q => (step p q).bind fun q' => (walkPath p k q').map (q' :: ·)

def advanceTarget (s : State) (q : Pos) : Option Pos := do
  let r ← s.roll
  let path ← walkPath s.turn r q
  let t ← path.getLast?
  guard (path.all fun x => !isGoal x || s.board x == none)
  guard (s.board t != some s.turn)
  pure t

def setCell {α β : Type} [DecidableEq α] (b : α → β) (q : α) (v : β) : α → β :=
  fun j => if j = q then v else b j

def Player.next (p : Player) : Player := p + 1 -- +1 sodass Player 1-4 statt 0-3

def goalCount (b : Pos → Option Player) (p : Player) : Nat :=
  (List.finRange 4).countP fun k => b (zielPos p k.val) == some p

def State.init : State :=
  { board := fun _ => none, reserve := fun _ => 4, roll := none, turn := 0 }

def State.RuleLegal0 (s : State) : Move → Prop
  | .roll r    => s.roll = none ∧ 0 ≤ r ∧ r ≤ 5
  | .enter     => s.roll = some 6 ∧ 0 < s.reserve s.turn ∧ s.board (start s.turn) ≠ some s.turn
  | .advance q => s.board q = some s.turn ∧ (advanceTarget s q).isSome
  | .pass      => s.roll ≠ none

def State.rank (s : State) : Move → Nat
  | .roll _    => 0
  | .enter     => 0
  | .advance q =>
      if s.roll = some 6 ∧ 0 < s.reserve s.turn ∧ q = start s.turn then 0
      else if 0 < s.reserve s.turn ∧ q = start s.turn then 1
      else 3
  | .pass      => 9

def State.RuleLegal (s : State) (m : Move) : Prop :=
  s.RuleLegal0 m ∧ ∀ m', s.RuleLegal0 m' → s.rank m ≤ s.rank m'

def State.outcome (s : State) : Outcome Player :=
  match (List.finRange 4).find? (fun p => goalCount s.board p == 4) with
  | some p => .win p
  | none   => .ongoing

def State.Legal (s : State) (m : Move) : Prop := s.outcome = .ongoing ∧ s.RuleLegal m

/--
Figur von `s.turn` landet auf `t`; eine dort stehende fremde Figur geht in ihren Vorrat zurück.
-/
def State.land (s : State) (b : Pos → Option Player) (t : Pos) :
    (Pos → Option Player) × (Player → Nat) :=
  (setCell b t (some s.turn),
   match s.board t with
   | some o => fun p => if p = o then s.reserve p + 1 else s.reserve p
   | none   => s.reserve)

/--
Bei einer 6 bleibt derselbe Spieler dran.
-/
def State.finish (s : State) (b : Pos → Option Player) (r : Player → Nat) : State :=
  { board := b, reserve := r, roll := none,
    turn := if s.roll = some 6 then s.turn else s.turn.next }

def State.apply (s : State) : Move → State
  | .roll r    => { s with roll := some (r.val + 1) } --+1 da 0-5
  | .pass      => { s with roll := none, turn := s.turn.next }
  | .enter     =>
      let (b, r) := s.land s.board (start s.turn)
      s.finish b (fun p => if p = s.turn then r p - 1 else r p)
  | .advance q =>
      match advanceTarget s q with
      | some t => let (b, r) := s.land (setCell s.board q none) t; s.finish b r
      | none   => s

/--
Beweise
- Datentest
- Vertrag von apply
- Phase
- Figurenerhaltung
- Fortschritt
- Nicht-Terminierung
- Ziel ist sicher
- Eigene Figur nie geschlagen
- Zuggenerator
- Siegbarkeit
- Terminierung unter Fairness
- Variantenvergleich
-/
