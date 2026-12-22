import Target
import Battery90

open Matrix
open scoped BigOperators

namespace Battery830B

theorem ratio_of_single_active {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ℝ) (i : Fin n) (hi : BatteryPositiveField.activeModeEnergy G h i < 0)
    (hz : ∀ j : Fin n, j ≠ i → BatteryPositiveField.activeModeEnergy G h j = 0) :
    BatteryPositiveField.activeEnergySum G h < 0 ∧
      BatteryPositiveField.powerRatio G h =
        (∑ j : Fin n, (⇑((isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix :
          (G.adjMatrix ℝ).IsHermitian).eigenvectorBasis i)) j) ^ 2 := by
  have he : BatteryPositiveField.activeEnergySum G h = BatteryPositiveField.activeModeEnergy G h i := by
    unfold BatteryPositiveField.activeEnergySum
    exact Finset.sum_eq_single i (fun j _ hj => hz j hj) (by simp)
  refine ⟨he ▸ hi, ?_⟩
  unfold BatteryPositiveField.powerRatio
  dsimp only
  rw [he, Finset.sum_eq_single i, mul_div_cancel_right₀ _ hi.ne]
  · intro j _ hj
    rw [hz j hj, mul_zero]
  · simp

theorem ratio_of_unique_negative {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : ℝ) (i : Fin n) (hi : BatteryPositiveField.activeModeEnergy G h i < 0)
    (hu : ∀ j : Fin n, BatteryPositiveField.activeModeEnergy G h j < 0 → j = i) :
    BatteryPositiveField.activeEnergySum G h < 0 ∧
      BatteryPositiveField.powerRatio G h =
        (∑ j : Fin n, (⇑((isHermitian_iff_isSymm.mpr G.isSymm_adjMatrix :
          (G.adjMatrix ℝ).IsHermitian).eigenvectorBasis i)) j) ^ 2 := by
  apply ratio_of_single_active G h i hi
  intro j hj
  apply le_antisymm
  · unfold BatteryPositiveField.activeModeEnergy
    exact min_le_right _ _
  · exact le_of_not_gt (fun hn => hj (hu j hn))

theorem graph_sublevel_unique {i j : Fin 90}
    (hi : (isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
      (graph.adjMatrix ℝ).IsHermitian).eigenvalues i < -(427 / 80 : ℝ))
    (hj : (isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
      (graph.adjMatrix ℝ).IsHermitian).eigenvalues j < -(427 / 80 : ℝ)) :
    i = j :=
  sublevel_index_unique _ (427 / 80) coreSum graph_shifted_nonneg hi hj

theorem ratio_at_21_over_8 (hm : graph.edgeFinset.card = 183) (i : Fin 90)
    (hi : (isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
      (graph.adjMatrix ℝ).IsHermitian).eigenvalues i < -(427 / 80 : ℝ)) :
    BatteryPositiveField.activeEnergySum graph (21 / 8) < 0 ∧
      BatteryPositiveField.powerRatio graph (21 / 8) =
        (∑ j : Fin 90, (⇑((isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
          (graph.adjMatrix ℝ).IsHermitian).eigenvectorBasis i)) j) ^ 2 := by
  let hA : (graph.adjMatrix ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix
  have hs (j : Fin 90) : BatteryPositiveField.activeModeEnergy graph (21 / 8) j < 0 ↔
      hA.eigenvalues j < -(427 / 80 : ℝ) := by
    unfold BatteryPositiveField.activeModeEnergy
    dsimp only
    rw [min_lt_iff]
    norm_num [hm, hA]
    constructor <;> intro hj <;> linarith only [hj]
  exact ratio_of_unique_negative graph (21 / 8) i ((hs i).2 hi)
    (fun j hj => graph_sublevel_unique ((hs j).1 hj) hi)

end Battery830B
