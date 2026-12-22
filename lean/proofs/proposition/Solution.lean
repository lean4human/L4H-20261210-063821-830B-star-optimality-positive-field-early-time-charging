import Target
import BatteryWitness

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hle := h 90 Battery830B.graph (21 / 8) (by norm_num) Battery830B.graph_nonempty
    (by norm_num) (by simpa only [Nat.cast_ofNat] using Battery830B.field_in_star_window)
    Battery830B.exact_ratio.1
  norm_num at hle
  linarith only [hle, Battery830B.star_strict_gap]
