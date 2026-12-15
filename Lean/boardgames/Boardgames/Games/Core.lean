namespace Core

inductive CoreOutcome (P : Type) | win (p : P) | draw | ongoing
  deriving DecidableEq, Repr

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

theorem Run.unique {s t : S} {tr : List M} (hs : Run s tr) (ht : Run t tr) :
    s = t := hs.replay.symm.trans ht.replay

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

class MoveGenerator (S : Type) (M : outParam Type) where
  legalMoves : S → List M

open MoveGenerator
variable [MoveGenerator S M]

class CorrectMoveGenerator (S : Type) {M P : Type} [Game S M P]
    [MoveGenerator S M] : Prop where
  correct : ∀ (s : S) (m : M), m ∈ legalMoves s ↔ Game.Legal s m

variable [CorrectMoveGenerator S]

theorem terminal_no_moves {s : S} (h : Game.outcome s ≠ .ongoing) :
    legalMoves s = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro m hm
  exact h ((CorrectMoveGenerator.correct s m).mp hm).1

theorem moves_empty_iff_terminal [DeadlockFree S] {s : S} (hr : Reachable s) :
    legalMoves s = [] ↔ Game.outcome s ≠ .ongoing := by
  refine ⟨?_, terminal_no_moves⟩
  intro empty ongoing
  obtain ⟨m, hm⟩ := DeadlockFree.progress s hr ongoing
  have mem := (CorrectMoveGenerator.correct s m).mpr hm
  simp [empty] at mem

variable [DecidableEq M]

def step (s : S) (m : M) : Option S :=
  if m ∈ legalMoves s then some (Game.apply s m) else none

def execute (s : S) : List M → Option S
  | [] => some s
  | m :: ms => (step s m).bind fun t => execute t ms

theorem step_iff {s t : S} {m : M} :
    step s m = some t ↔ Game.Legal s m ∧ Game.apply s m = t := by
  simp [step, CorrectMoveGenerator.correct]

theorem step_reachable {s t : S} {m : M} (hr : Reachable s)
    (h : step s m = some t) : Reachable t := by
  obtain ⟨hl, rfl⟩ := step_iff.mp h
  exact .step hr hl

omit [CorrectMoveGenerator S] in
theorem execute_append (s : S) (xs ys : List M) :
    execute s (xs ++ ys) = (execute s xs).bind fun t => execute t ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons m ms ih => simp [execute, ih, Option.bind_assoc]

-- Even from a custom starting position, a successful check agrees with replay.
omit [CorrectMoveGenerator S] in
theorem execute_eq_foldl {s : S} {tr : List M} (h : (execute s tr).isSome = true) :
    execute s tr = some (tr.foldl Game.apply s) := by
  induction tr generalizing s with
  | nil => rfl
  | cons m ms ih =>
    by_cases hm : m ∈ legalMoves s
    · simp [execute, step, hm] at h ⊢
      exact ih h
    · simp [execute, step, hm] at h

theorem Run.execute_eq {s : S} {tr : List M} (h : Run s tr) :
    execute Game.init tr = some s := by
  induction h with
  | nil => rfl
  | snoc _ hl ih =>
    rw [execute_append, ih]
    simp [execute, step, (CorrectMoveGenerator.correct _ _).mpr hl]

theorem Run.extend {s t : S} {tr ms : List M} (h : Run s tr)
    (he : execute s ms = some t) : Run t (tr ++ ms) := by
  induction ms generalizing s tr with
  | nil =>
    simp [execute] at he
    simpa [he] using h
  | cons m ms ih =>
    rw [execute, Option.bind_eq_some_iff] at he
    obtain ⟨u, hu, rest⟩ := he
    obtain ⟨hl, rfl⟩ := step_iff.mp hu
    simpa using ih (Run.snoc h hl) rest

theorem execute_iff_run {s : S} {tr : List M} :
    execute Game.init tr = some s ↔ Run s tr :=
  ⟨fun h => by simpa using Run.extend Run.nil h, Run.execute_eq⟩

theorem execute_invariant (Q : S → Prop) (h0 : Q Game.init)
    (hs : ∀ s m, Q s → Game.Legal s m → Q (Game.apply s m))
    {s : S} {tr : List M} (h : execute Game.init tr = some s) : Q s :=
  Game.invariant Q h0 hs s (execute_iff_run.mp h).reachable

end Core
