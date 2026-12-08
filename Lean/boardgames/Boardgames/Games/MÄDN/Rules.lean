/-!
This Module contains the formal definition of the game Mensch Ärgere Dich Nicht
-/

namespace Maedn

abbrev Player := Fin 4
abbrev Pos := Fin 56
def pos (n : Nat) : Pos := ⟨n % 56, Nat.mod_lt _ (by decide)⟩

def start    (p : Player) : Pos := pos (10 * p.val)
def zielPos  (p : Player) (k : Nat) : Pos := pos (40 + 4 * p.val + k)

def next (p : Player) (q : Pos) : Option Pos :=
  let n := q.val
  if n < 40 then
    if n == (10 * p.val + 39) % 40 then some (zielPos p 0) else some (pos ((n + 1) % 40))
  else if n == 40 + 4 * p.val + 3 then none
  else if 40 + 4 * p.val ≤ n && n < 40 + 4 * p.val + 3 then some (pos (n + 1))
  else none

def walk (p : Player) : Nat → Pos → Option Pos
  | 0,     q => some q
  | k + 1, q => (next p q).bind (walk p k)

example : ∀ p : Player, walk p 43 (start p) = some (zielPos p 3) := by decide
example : ∀ p : Player, walk p 44 (start p) = none := by decide

structure State where
  board : Pos → Option Player
  reserve  : Player → Nat
  roll  : Option Nat
  turn  : Player

inductive Move | roll (r : Fin 6) | enter | advance (q : Pos) | pass
