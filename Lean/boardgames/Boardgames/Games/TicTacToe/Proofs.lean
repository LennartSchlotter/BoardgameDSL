import Boardgames.Games.TicTacToe.Rules


namespace TicTacToe

theorem legalMoves_iff (s : State) (i : Fin 9) :
    i ∈ s.legalMoves ↔ s.Legal i := by
  change i ∈ s.legalMoves ↔ s.outcome = .ongoing ∧ s.board i = none
  by_cases h : s.outcome = .ongoing <;> simp [State.legalMoves, h]

instance : Core.CorrectMoveGenerator State where
  correct := legalMoves_iff

private theorem ongoing_board {s : State} (h : s.outcome = .ongoing) :
    hasLine s.board .X = false ∧ hasLine s.board .O = false ∧ full s.board = false := by
  unfold State.outcome at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · simp_all

/-- Solange das Spiel läuft, gibt es ein freies Feld. -/
theorem legal_move_possible (s : State) (h : s.outcome = .ongoing) :
    ∃ i, s.Legal i := by
  have notFull : ¬ ∀ i, (s.board i).isSome = true := by
    simpa [full] using (ongoing_board h).2.2
  obtain ⟨i, hi⟩ := Classical.not_forall.mp notFull
  exact ⟨i, h, show s.board i = none by simpa using hi⟩

instance : Core.DeadlockFree State where
  progress s _ h := legal_move_possible s h

@[simp] theorem game_init : (Core.Game.init : State) = State.init := rfl
@[simp] theorem game_apply (s : State) (i : Fin 9) :
    Core.Game.apply s i = s.apply i := rfl

theorem apply_sets (s : State) (i : Fin 9) :
    (s.apply i).board i = some s.turn := by simp [State.apply]

theorem apply_other_unchanged (s : State) (i j : Fin 9) (h : j ≠ i) :
    (s.apply i).board j = s.board j := by simp [State.apply, h]

/-- Ein Feld ist genau dann belegt, wenn es in der Zugfolge vorkommt. -/
theorem run_board {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    ∀ j, (s.board j).isSome = true ↔ j ∈ tr := by
  induction h with
  | nil => intro j; simp [State.init]
  | @snoc s tr i _ _ ih =>
    intro j
    by_cases hj : j = i
    · subst j
      simp [apply_sets]
    · simp [apply_other_unchanged s i j hj, ih j, hj]

/-- Ein legaler Zug kann kein früher gespieltes Feld wiederverwenden. -/
theorem run_nodup {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    tr.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @snoc s tr i hr hl ih =>
    have empty : s.board i = none := hl.2
    have fresh : i ∉ tr := by
      rw [← run_board hr i, empty]
      simp
    simp [List.nodup_append, ih]
    intro j hj equal
    exact fresh (equal ▸ hj)

theorem run_length_le_nine {s : State} {tr : List (Fin 9)} (h : Run s tr) :
    tr.length ≤ 9 := by
    intro i _
    exact List.mem_finRange i
  simpa using (run_nodup h).length_le_of_subset fields

/-- Wäre das Spiel noch offen, gäbe es laut Core einen zehnten legalen Zug. -/
theorem finished_after_nine {s : State} {tr : List (Fin 9)}
    (h : Run s tr) (hlen : tr.length = 9) : s.outcome ≠ .ongoing := by
  intro ongoing
  obtain ⟨i, hi⟩ := Core.DeadlockFree.progress s h.reachable ongoing
  have bound := run_length_le_nine (Core.Run.snoc h hi)
  simp [hlen] at bound

theorem outcome_ongoing {s : State} (h : s.outcome = .ongoing) :
    hasLine s.board .X = false ∧ hasLine s.board .O = false := by
  obtain ⟨hx, ho, _⟩ := ongoing_board h
  exact ⟨hx, ho⟩

/-- Ein Zug von p kann keine neue Gewinnlinie für q erzeugen. -/
theorem hasLine_set {b : Board} {i : Fin 9} {p q : Player} (hne : p ≠ q) :
    hasLine (fun j => if j = i then some p else b j) q = true →
    hasLine b q = true := by
  have previous (j : Fin 9) (hj : (if j = i then some p else b j) = some q) :
      b j = some q := by
    by_cases h : j = i
    · simp [h, hne] at hj
    · simpa [h] using hj
  intro line
  simp only [hasLine, List.any_eq_true, decide_eq_true_eq] at line ⊢
  obtain ⟨⟨a, c, d⟩, mem, ha, hc, hd⟩ := line
  exact ⟨(a, c, d), mem, previous a ha, previous c hc, previous d hd⟩

theorem not_both_win {s : State} (h : Reachable s) :
    ¬ (hasLine s.board .X = true ∧ hasLine s.board .O = true) := by
  cases h with
  | init => simp [State.init, hasLine, lines]
  | @step s i _ legal =>
    obtain ⟨hx, ho⟩ := outcome_ongoing (s := s) legal.1
    rintro ⟨xWins, oWins⟩
    cases turn : s.turn with
    | X =>
      have old := hasLine_set (b := s.board) (i := i) (p := .X) (q := .O)
        (by decide) (by simpa [State.apply, turn] using oWins)
      simp [ho] at old
    | O =>
      have old := hasLine_set (b := s.board) (i := i) (p := .O) (q := .X)
        (by decide) (by simpa [State.apply, turn] using xWins)
      simp [hx] at old

end TicTacToe
