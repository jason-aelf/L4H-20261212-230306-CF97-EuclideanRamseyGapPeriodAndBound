import Target
import RamseyGap.Stability

theorem wishpool_solution : wishpool_target_prop := by
  intro p M hp hM u v
  have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hM' : 0 < M := by omega
  exact ⟨RamseyGap.half_period hp' hM' u, RamseyGap.max_stability hp' hM' u v⟩
