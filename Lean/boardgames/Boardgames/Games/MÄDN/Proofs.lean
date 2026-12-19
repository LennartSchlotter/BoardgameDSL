import Boardgames.Games.MÄDN.Rules

namespace Maedn

theorem mem_allMoves (m : Move) : m ∈ allMoves := by
  cases m <;> simp [allMoves]

theorem mem_candidates (s : State) (m : Move) :
    m ∈ s.candidates ↔ s.Candidate m := by
  simp [State.candidates, mem_allMoves]

theorem legalMoves_iff (s : State) (m : Move) :
    m ∈ s.legalMoves ↔ s.Legal m := by
  change m ∈ s.legalMoves ↔ s.outcome = .ongoing ∧ s.RuleLegal m
  by_cases h : s.outcome = .ongoing
    simp [State.legalMoves, h, List.all_eq_true, mem_candidates, State.RuleLegal]
  · simp [State.legalMoves, h]

instance : Core.CorrectMoveGenerator State where
  correct := legalMoves_iff

theorem candidate_exists (s : State) : ∃ m, m ∈ s.candidates := by
  by_cases h : s.roll = none
  · exact ⟨.roll 0, (mem_candidates s _).mpr h⟩
  · exact ⟨.pass, (mem_candidates s _).mpr h⟩

theorem legal_move_possible (s : State) (h : s.outcome = .ongoing) :
    ∃ m, s.Legal m := by
  obtain ⟨first, hf⟩ := candidate_exists s
  have member : s.rank first ∈ s.candidates.map s.rank := List.mem_map_of_mem hf
  obtain ⟨best, hbest⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_mem member)
  obtain ⟨present, least⟩ := List.min?_eq_some_iff.mp hbest
  obtain ⟨m, hm, rank⟩ := List.mem_map.mp present
  refine ⟨m, h, (mem_candidates s m).mp hm, ?_⟩
  intro other ho
  rw [rank]
  exact least _ (List.mem_map_of_mem ((mem_candidates s other).mpr ho))

instance : Core.DeadlockFree State where
  progress s _ h := legal_move_possible s h

theorem pass_only_if_stuck (s : State) (h : s.Legal .pass) :
    ∀ m, s.Candidate m → m = .pass := by
  intro m hm
  have priority : s.rank .pass ≤ s.rank m := h.2.2 m hm
  cases m with
  | roll _ | enter => simp [State.rank] at priority
  | advance q =>
    simp only [State.rank] at priority
    split at priority <;> simp at priority
  | pass => rfl

end Maedn
