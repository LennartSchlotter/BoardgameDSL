import Boardgames.Games.Mühle.Rules

namespace Mühle
theorem ruleLegal_same_kind {s : State} {m n : Move}
    (hm : s.RuleLegal m) (hn : s.RuleLegal n) : m.kind = n.kind :=
  Option.some.inj (hm.1.symm.trans hn.1)

theorem mem_candidates (phase : Option Kind) (m : Move) :
    m ∈ candidates phase ↔ phase = some m.kind := by
  cases phase with
  | none => simp [candidates]
  | some k =>
    cases k <;> cases m <;> simp [candidates, allPositions, Move.kind]

theorem legalMoves_iff (s : State) (m : Move) :
    m ∈ s.legalMoves ↔ s.Legal m := by
  change m ∈ s.legalMoves ↔ s.outcome = .ongoing ∧ s.RuleLegal m
  by_cases h : s.outcome = .ongoing
    simp [State.legalMoves, h, mem_candidates, State.RuleLegal]
    simp [State.legalMoves, h]

instance : Core.CorrectMoveGenerator State where
  correct := legalMoves_iff

def RemovalHasMill (s : State) : Prop :=
  s.mustRemove = true → ∃ q, inMill s.board s.turn q = true

theorem finish_hasMill (s : State) (q : Pos) : RemovalHasMill (s.finish q) := by
  unfold State.finish
  split
  next hMill =>
    intro _
    exact ⟨q, hMill⟩
  · simp [RemovalHasMill]

theorem apply_hasMill (s : State) (m : Move) : RemovalHasMill (s.apply m) := by
  cases m with
  | place q => exact finish_hasMill _ q
  | slide _ b => exact finish_hasMill _ b
  | jump _ b => exact finish_hasMill _ b
  | remove _ => simp [State.apply, RemovalHasMill]

theorem reachable_removal_hasMill (s : State) (h : Core.Reachable s) :
    RemovalHasMill s := by
  have initial : RemovalHasMill State.init := by simp [RemovalHasMill, State.init]
  exact Core.Game.invariant RemovalHasMill initial (fun t m _ _ => apply_hasMill t m) s h

end Mühle
