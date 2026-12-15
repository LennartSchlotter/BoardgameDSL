import Boardgames.Games.Core
import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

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
  [(0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6)]

def hasLine (b : Board) (p : Player) : Bool :=
  lines.any fun (a, c, d) => decide (b a = some p ∧ b c = some p ∧ b d = some p)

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
    turn  := s.turn.other }

instance : Core.Game State (Fin 9) Player where
  init := State.init
  toMove := State.turn
  moveLegal s i := s.board i = none
  apply := State.apply
  outcome := State.outcome

abbrev State.Legal (s : State) (i : Fin 9) := Core.Game.Legal s i
abbrev Reachable (s : State) := Core.Reachable s
abbrev Run (s : State) (tr : List (Fin 9)) := Core.Run s tr

@[simp] theorem game_init : (Core.Game.init : State) = State.init := rfl
@[simp] theorem game_apply (s : State) (i : Fin 9) :
    Core.Game.apply s i = s.apply i := rfl

/--
Making a move updates the square to the current player's mark
-/
theorem apply_sets (s : State) (i : Fin 9) :
    (s.apply i).board i = some s.turn := by simp [State.apply]

/-
If a position's outcome is "ongoing" then neither player has completed a line on the board
-/
theorem outcome_ongoing {s : State} (h : s.outcome = .ongoing) :
    hasLine s.board .X = false ∧ hasLine s.board .O = false := by
  unfold State.outcome at h --unfold the abstract State.outcome by its concrete definition
  split at h -- case analysis on the conditionals / match that appear in h
  · simp_all
  · split at h
    · simp_all
    · simp_all

/-
Placing a player in an empty or occupied board position cannot destroy an existing winning line for
another player
-/
theorem hasLine_set {b : Board} {i : Fin 9} {p q : Player} (hne : p ≠ q) :
    hasLine (fun j => if j = i then some p else b j) q = true →
    hasLine b q = true := by
  intro h
  simp only [hasLine, List.any_eq_true, decide_eq_true_eq] at h ⊢ -- Unfold hasLine
  obtain ⟨⟨a, c, d⟩, hmem, ha, hc, hd⟩ := h --Extracts the winning line
  refine ⟨(a, c, d), hmem, ?_, ?_, ?_⟩ --Proposes the exact same winning line for the original board
  · by_cases h : a = i
    · simp [h] at ha
      exact absurd ha hne
    · simpa [h] using ha
  · by_cases h : c = i
    · simp [h] at hc
      exact absurd hc hne
    · simpa [h] using hc
  · by_cases h : d = i
    · simp [h] at hd
      exact absurd hd hne
    · simpa [h] using hd

/-
Only one player can win
-/
theorem not_both_win {s : State} (h : Reachable s) :
    ¬ (hasLine s.board .X = true ∧ hasLine s.board .O = true) := by
  cases h with -- splits reachable into its two constructors
  --Base case, unfolding the init/hasLine/lines and closes the goal as no lines
  | init => simp [State.init, hasLine, lines]
  --inductive step, a move from a prior reachable state leads to the current state
  | @step s' i _ hl =>
    obtain ⟨hx, ho⟩ := outcome_ongoing hl.1
    rintro ⟨hx', ho'⟩
    cases ht : s'.turn
    · have := hasLine_set (b := s'.board) (p := .X) (q := .O) (by decide)
        (by simpa [game_apply, State.apply, ht] using ho')
      simp_all
    · have := hasLine_set (b := s'.board) (p := .O) (q := .X) (by decide)
        (by simpa [game_apply, State.apply, ht] using hx')
      simp_all

theorem apply_other_unchanged (s : State) (i j : Fin 9) (h : j ≠ i) :
    (s.apply i).board j = s.board j := by
  simp [State.apply, h]

/-
While in state "ongoing" there is a valid move possible
-/
theorem legal_move_possible (s : State) (h : s.outcome = .ongoing) :
    ∃ i, s.Legal i := by
  have hfull : full s.board = false := by
    unfold State.outcome at h
    by_cases hX : hasLine s.board Player.X = true
    · simp [hX] at h
    · by_cases hO : hasLine s.board Player.O = true
      · simp [hX, hO] at h
      · by_cases hFull : full s.board = true
        · simp [hX, hO, hFull] at h
        · simpa using hFull
  have hnot : ¬ ∀ i : Fin 9, (s.board i).isSome = true := by
    simpa [full] using hfull
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hnot
  exact ⟨i, h, show s.board i = none by simpa using hi⟩

instance : Core.DeadlockFree State where
  progress s _ h := legal_move_possible s h

def State.legalMoves (s : State) : List (Fin 9) :=
  if s.outcome = .ongoing then
    (List.finRange 9).filter fun i => (s.board i).isNone
  else []

instance : Core.MoveGenerator State (Fin 9) where
  legalMoves := State.legalMoves

theorem legalMoves_iff (s : State) (i : Fin 9) :
    i ∈ s.legalMoves ↔ s.Legal i := by
  change i ∈ s.legalMoves ↔ s.outcome = .ongoing ∧ s.board i = none
  by_cases h : s.outcome = .ongoing <;> simp [State.legalMoves, h]

instance : Core.CorrectMoveGenerator State where
  correct := legalMoves_iff

example : (Core.execute State.init [0, 3, 1, 4, 2]).map State.outcome = some (.win .X) := by
  decide

example : Core.execute State.init [0, 0] = none := by decide
example : Core.execute State.init [0, 3, 1, 4, 2, 5] = none := by decide

/--
-> Invariante über die Spielverlaufsliste tr
-> Ein Feld ist belegt, wenn es in TR vorkommt
-> Daraus folgt, dass tr keine Dopplungen hat und es gibt nur 9 Felder
-/
theorem run_board {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    ∀ j, (s.board j).isSome = true ↔ j ∈ tr := by
  induction h with
  | nil => intro j; simp [State.init]
  | @snoc s tr i hr hl ih =>
    intro j
    rw [game_apply]
    by_cases hj : j = i
    · subst hj
      rw [apply_sets]
      simp
    · rw [apply_other_unchanged s i j hj, ih j, List.mem_append]
      simp [hj]

theorem run_nodup {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    tr.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @snoc s tr i hr hl ih =>
    have hnone : (s.board i).isSome = false := by
      have hempty : s.board i = none := hl.2
      simp [hempty]
    have hnotmem : i ∉ tr := by
      intro hmem
      have hsome : (s.board i).isSome = true := (run_board hr i).mpr hmem
      simp [hnone] at hsome
    rw [List.nodup_append]
    refine ⟨ih, List.nodup_singleton i, ?_⟩
    intro x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    intro hxeq
    subst hxeq
    exact hnotmem hx

theorem run_length_le_nine {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    tr.length ≤ 9 := by
  simpa using List.Nodup.length_le_card (run_nodup h)

theorem finished_after_nine {s : State} {tr : List (Fin 9)}
    (h : Run s tr) (hlen : tr.length = 9) : s.outcome ≠ .ongoing := by
  intro ongoing
  obtain ⟨i, hi⟩ := Core.DeadlockFree.progress s h.reachable ongoing
  have bound := run_length_le_nine (Core.Run.snoc h hi)
  simp [hlen] at bound

end TicTacToe
