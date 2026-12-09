-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GlobalMinimum

open D5.S3.Combinatorics.Graph.UnicyclicMinimization

theorem wishpool_solution : wishpool_target_prop := by
  intro n c hrange
  have hfeasible : c + 3 ≤ n := by
    rcases hrange with ⟨_, h⟩ | h
    · exact (Nat.add_le_add_left (by decide : 3 ≤ 5) c).trans h
    · exact h.le
  constructor
  · exact global_attainment hfeasible
  · intro V _ G hG
    have hcase : EqualityCase G n c = UnicyclicCutMinima.EqualityCase G n c := by
      rfl'
    simpa only [hcase] using! result (show InClass G n c from hG)
