import Mathlib

open Matrix
open scoped BigOperators


/-- The negative part of the mode energy in equation (14), written as a nonpositive number. -/
noncomputable def BatteryPositiveField.activeModeEnergy {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : ℝ) (k : Fin n) : ℝ :=
  let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  min (((n : ℝ) / (G.edgeFinset.card : ℝ)) * hA.eigenvalues k + h) 0

/-- The denominator of equation (16) is negative exactly when a mode is active. -/
noncomputable def BatteryPositiveField.activeEnergySum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : ℝ) : ℝ :=
  ∑ k, BatteryPositiveField.activeModeEnergy G h k

/-- The spectral ratio in equation (16), used on its nonzero-denominator domain. -/
noncomputable def BatteryPositiveField.powerRatio {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : ℝ) : ℝ :=
  let hA : (G.adjMatrix ℝ).IsHermitian := isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix
  (∑ k : Fin n, (∑ j : Fin n, (⇑(hA.eigenvectorBasis k)) j) ^ 2 *
      BatteryPositiveField.activeModeEnergy G h k) / BatteryPositiveField.activeEnergySum G h


/-- Claim 1(i) for positive local fields in the spectral formulation of equation (16).
Observation 2 gives the star's active range and its unchanged ratio throughout that range. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : ℝ),
    2 ≤ n → G.edgeSet.Nonempty → 0 < h →
    h < (n : ℝ) / Real.sqrt ((n : ℝ) - 1) →
    BatteryPositiveField.activeEnergySum G h < 0 →
    BatteryPositiveField.powerRatio G h ≤ (n : ℝ) / 2 - Real.sqrt ((n : ℝ) - 1)
