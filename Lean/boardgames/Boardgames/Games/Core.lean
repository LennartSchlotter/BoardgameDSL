namespace Core

inductive CoreOutcome (P : Type) | win (p : P) | draw | ongoing
  deriving DecidableEq

/-- The state type determines the canonical rules, move type and player type. -/
class Game (S : Type) (M P : outParam Type) where
  init : S
  toMove : S → P
  moveLegal : S → M → Prop
  apply : S → M → S
  outcome : S → CoreOutcome P

variable {S M P : Type} [Game S M P]

def Game.Legal (s : S) (m : M) : Prop :=
  Game.outcome s = .ongoing ∧ Game.moveLegal s m

inductive Reachable : S → Prop
  | init : Reachable Game.init
  | step {s : S} {m : M} : Reachable s → Game.Legal s m → Reachable (Game.apply s m)

theorem Game.invariant (Q : S → Prop)
    (h0 : Q Game.init) (hs : ∀ s m, Q s → Game.Legal s m → Q (Game.apply s m)) :
    ∀ s, Reachable s → Q s := by
  intro s h
  induction h with
  | init => exact h0
  | step _ hl ih => exact hs _ _ ih hl

/-- A chronological trace of legal moves from the initial state. -/
inductive Run : S → List M → Prop
  | nil : Run Game.init []
  | snoc {s : S} {tr : List M} {m : M} :
      Run s tr → Game.Legal s m → Run (Game.apply s m) (tr ++ [m])

theorem Run.replay {s : S} {tr : List M} (h : Run s tr) :
    tr.foldl Game.apply Game.init = s := by
  induction h with
  | nil => rfl
  | snoc _ _ ih => rw [List.foldl_append, ih]; rfl

theorem Run.reachable {s : S} {tr : List M} (h : Run s tr) : Reachable s := by
  induction h with
  | nil => exact .init
  | snoc _ hl ih => exact .step ih hl

theorem reachable_iff_run (s : S) : Reachable s ↔ ∃ tr, Run s tr := by
  constructor
  · intro h
    induction h with
    | init => exact ⟨[], .nil⟩
    | step _ hl ih =>
      obtain ⟨tr, hr⟩ := ih
      exact ⟨_, .snoc hr hl⟩
  · rintro ⟨_, hr⟩
    exact hr.reachable

def Deadlock (s : S) : Prop :=
  Game.outcome s = .ongoing ∧ ¬ ∃ m, Game.Legal s m

class DeadlockFree (S : Type) {M P : Type} [Game S M P] : Prop where
  progress : ∀ s : S, Reachable s → Game.outcome s = .ongoing → ∃ m, Game.Legal s m

theorem Run.no_deadlock [DeadlockFree S] {s : S} {tr : List M} (h : Run s tr) :
    ¬ Deadlock s := by
  rintro ⟨ongoing, stuck⟩
  exact stuck (DeadlockFree.progress s h.reachable ongoing)

end Core
