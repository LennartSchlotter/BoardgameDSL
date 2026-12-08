namespace Core

inductive CoreOutcome (P: Type) | win(p : P) | draw | ongoing

structure Game where
  State   : Type
  Move    : Type
  Player  : Type
  init    : State
  toMove  : State → Player
  moveLegal   : State → Move → Prop
  apply   : State → Move → State
  outcome : State → CoreOutcome Player

def Game.Legal (g : Game) (s : g.State) (m : g.Move) : Prop :=
  g.outcome s = .ongoing ∧ g.moveLegal s m

inductive Reachable (g : Game) : g.State → Prop
  | init : Reachable g g.init
  | step {s m} : Reachable g s → g.Legal s m → Reachable g (g.apply s m)

theorem Game.invariant (g : Game) (P : g.State → Prop)
    (h0 : P g.init) (hs : ∀ s m, P s → g.Legal s m → P (g.apply s m)) :
    ∀ s, Reachable g s → P s := by
  intro s h
  induction h with
  | init => exact h0
  | step _ hl ih => exact hs _ _ ih hl
