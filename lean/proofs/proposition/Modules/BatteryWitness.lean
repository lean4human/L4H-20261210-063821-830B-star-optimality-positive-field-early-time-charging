import BatteryRatio

open Matrix
open scoped BigOperators

namespace Battery830B

theorem edge_count : graph.edgeFinset.card = 183 := by
  have hcore : coreAdj *ᵥ (1 : Core → ℝ) = (5 : ℝ) • (1 : Core → ℝ) := by
    rw [coreAdj_action, one_dotProduct_one]
    funext i
    norm_num [Fintype.card_fin]
  have hones : (1 : Vertex → ℝ) = Sum.elim (1 : Core → ℝ) (1 : Branch → ℝ) := by
    funext i
    cases i <;> rfl
  have ha : graphSum.adjMatrix ℝ *ᵥ (1 : Vertex → ℝ) =
      Sum.elim ((33 : ℝ) • (1 : Core → ℝ)) ((2 : ℝ) • (1 : Branch → ℝ)) := by
    rw [adj_blocks, hones, Matrix.fromBlocks_mulVec]
    change Sum.elim (coreAdj *ᵥ (1 : Core → ℝ) + incidence *ᵥ (1 : Branch → ℝ))
      (incidenceᵀ *ᵥ (1 : Core → ℝ) + (0 : Matrix Branch Branch ℝ) *ᵥ (1 : Branch → ℝ)) = _
    rw [hcore, incidence_one, incidence_transpose_one, Matrix.zero_mulVec, add_zero, ← add_smul]
    norm_num
  have h := graphSum.natCast_card_dart_eq_dotProduct (α := ℝ)
  rw [ha, hones, sumElim_dotProduct_sumElim, smul_dotProduct, smul_dotProduct,
    one_dotProduct_one, one_dotProduct_one] at h
  norm_num only [Fintype.card_fin, smul_eq_mul, Nat.cast_ofNat] at h
  have h366 : (Fintype.card graphSum.Dart : ℝ) = 366 := by linarith only [h]
  have hc : Fintype.card graphSum.Dart = 366 := by exact_mod_cast h366
  rw [graphSum.dart_card_eq_twice_card_edges] at hc
  change (graphSum.comap vertexEquiv.symm).edgeFinset.card = 183
  rw [(SimpleGraph.Iso.comap vertexEquiv.symm graphSum).card_edgeFinset_eq]
  omega

noncomputable def rootDepth : ℝ := (Real.sqrt 249 - 5) / 2

theorem depth_quadratic : rootDepth ^ 2 + 5 * rootDepth = 56 := by
  have hd := Real.sq_sqrt (show (0 : ℝ) ≤ 249 by norm_num)
  unfold rootDepth
  nlinarith only [hd]

theorem depth_gt_cutoff : (427 / 80 : ℝ) < rootDepth := by
  have hd : (627 / 40 : ℝ) < Real.sqrt 249 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 249)]
      norm_num)
  unfold rootDepth
  linarith only [hd]

noncomputable def vectorSum : Vertex → ℝ := Sum.elim (fun _ => -rootDepth) (fun _ => 2)

noncomputable def activeVector : Fin 90 → ℝ := vectorSum ∘ vertexEquiv.symm

theorem activeVector_eigen :
    graph.adjMatrix ℝ *ᵥ activeVector = (-rootDepth) • activeVector := by
  have hcore : coreAdj *ᵥ (1 : Core → ℝ) = (5 : ℝ) • (1 : Core → ℝ) := by
    rw [coreAdj_action, one_dotProduct_one]
    funext i
    norm_num [Fintype.card_fin]
  have e : activeVector ∘ vertexEquiv = vectorSum := by
    funext i
    simp only [activeVector, Function.comp_apply, Equiv.symm_apply_apply]
  funext i
  obtain ⟨j, rfl⟩ := vertexEquiv.surjective i
  rw [mulVec_transport, e, adj_blocks, Matrix.fromBlocks_mulVec]
  have hx : vectorSum ∘ Sum.inl = (-rootDepth) • (1 : Core → ℝ) := by
    funext a
    simp [vectorSum]
  have hy : vectorSum ∘ Sum.inr = (2 : ℝ) • (1 : Branch → ℝ) := by
    funext b
    simp [vectorSum]
  rw [hx, hy]
  change Sum.elim (coreAdj *ᵥ ((-rootDepth) • (1 : Core → ℝ)) +
      incidence *ᵥ ((2 : ℝ) • (1 : Branch → ℝ)))
    (incidenceᵀ *ᵥ ((-rootDepth) • (1 : Core → ℝ)) +
      (0 : Matrix Branch Branch ℝ) *ᵥ ((2 : ℝ) • (1 : Branch → ℝ))) j =
    (-rootDepth) * vectorSum (vertexEquiv.symm (vertexEquiv j))
  rw [Equiv.symm_apply_apply, Matrix.zero_mulVec, add_zero, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hcore, incidence_one, incidence_transpose_one]
  cases j
  · simp only [Sum.elim_inl, vectorSum, Pi.add_apply, Pi.smul_apply, Pi.one_apply,
      smul_eq_mul, mul_one]
    nlinarith only [depth_quadratic]
  · simp only [Sum.elim_inr, vectorSum, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]

theorem activeVector_ne : activeVector ≠ 0 := by
  intro h
  have he := congrFun h (vertexEquiv (.inr 0))
  simp [activeVector, vectorSum] at he

theorem activeVector_sum : ∑ j, activeVector j = 168 - 6 * rootDepth := by
  rw [← vertexEquiv.sum_comp activeVector, Fintype.sum_sum_type]
  simp only [activeVector, Function.comp_apply, Equiv.symm_apply_apply, vectorSum,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

theorem activeVector_square : activeVector ⬝ᵥ activeVector = 336 + 6 * rootDepth ^ 2 := by
  unfold dotProduct
  rw [← vertexEquiv.sum_comp (fun j => activeVector j * activeVector j), Fintype.sum_sum_type]
  simp only [activeVector, Function.comp_apply, Equiv.symm_apply_apply, vectorSum,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

private theorem lowEigenvector_core_ne {v : Fin 90 → ℝ} (h0 : v ≠ 0)
    (he : graph.adjMatrix ℝ *ᵥ v = (-rootDepth) • v) : coreSum v ≠ 0 := by
  intro hz
  have h := graph_shifted_nonneg v hz
  rw [he, dotProduct_smul, smul_eq_mul] at h
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (self_dot_nonneg v) (Ne.symm (fun h => h0 (dotProduct_self_eq_zero.mp h)))
  have hn := mul_neg_of_neg_of_pos
    (show -rootDepth + (427 / 80 : ℝ) < 0 by linarith only [depth_gt_cutoff]) hpos
  linarith only [h, hn]

theorem activeVector_eq_smul {u : Fin 90 → ℝ} (hu0 : u ≠ 0)
    (hu : graph.adjMatrix ℝ *ᵥ u = (-rootDepth) • u) :
    ∃ c : ℝ, activeVector = c • u := by
  let c := coreSum activeVector / coreSum u
  let w := activeVector - c • u
  have hLu := lowEigenvector_core_ne hu0 hu
  have hwL : coreSum w = 0 := by
    dsimp only [w]
    rw [map_sub, map_smul, smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ hLu, sub_self]
  have hwe : graph.adjMatrix ℝ *ᵥ w = (-rootDepth) • w := by
    dsimp only [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, activeVector_eigen, hu, smul_sub]
    rw [smul_comm c (-rootDepth) u]
  have hw : w = 0 := by
    by_contra hw
    exact lowEigenvector_core_ne hw hwe hwL
  exact ⟨c, sub_eq_zero.mp hw⟩

theorem basis_overlap_of_active_index (i : Fin 90)
    (hi : (isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
      (graph.adjMatrix ℝ).IsHermitian).eigenvalues i = -rootDepth) :
    (∑ j : Fin 90, (⇑((isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix :
      (graph.adjMatrix ℝ).IsHermitian).eigenvectorBasis i)) j) ^ 2 =
        (168 - 6 * rootDepth) ^ 2 / (336 + 6 * rootDepth ^ 2) := by
  let hA : (graph.adjMatrix ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix
  let u : Fin 90 → ℝ := ⇑(hA.eigenvectorBasis i)
  change (∑ j, u j) ^ 2 = _
  have hu1 : u ⬝ᵥ u = 1 := by simpa [u] using basis_dot hA i i
  have hu0 : u ≠ 0 := by
    intro hu
    simp [hu] at hu1
  have hu := hA.mulVec_eigenvectorBasis i
  change graph.adjMatrix ℝ *ᵥ u = hA.eigenvalues i • u at hu
  rw [show hA.eigenvalues i = -rootDepth from hi] at hu
  obtain ⟨c, hc⟩ := activeVector_eq_smul hu0 hu
  have hs := activeVector_sum
  rw [hc] at hs
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hs
  have hn := activeVector_square
  rw [hc, smul_dotProduct, dotProduct_smul, hu1, smul_eq_mul, smul_eq_mul, mul_one] at hn
  have hden : 0 < 336 + 6 * rootDepth ^ 2 := by positivity
  apply (eq_div_iff hden.ne').2
  rw [← hs, ← hn]
  ring

theorem exact_overlap_value :
    (168 - 6 * rootDepth) ^ 2 / (336 + 6 * rootDepth ^ 2) =
      45 - 141 / Real.sqrt 249 := by
  have hd : 0 < Real.sqrt 249 := Real.sqrt_pos.2 (by norm_num)
  have hk : Real.sqrt 249 = 2 * rootDepth + 5 := by
    unfold rootDepth
    ring
  have hden : 0 < 336 + 6 * rootDepth ^ 2 := by positivity
  have hr : (45 : ℝ) - 141 / Real.sqrt 249 = (45 * Real.sqrt 249 - 141) / Real.sqrt 249 := by
    field_simp [hd.ne']
  rw [hr]
  apply (div_eq_div_iff hden.ne' hd.ne').2
  rw [hk]
  linear_combination (-468 * rootDepth - 2016) * depth_quadratic

theorem exact_ratio :
    BatteryPositiveField.activeEnergySum graph (21 / 8) < 0 ∧
      BatteryPositiveField.powerRatio graph (21 / 8) = 45 - 141 / Real.sqrt 249 := by
  let hA : (graph.adjMatrix ℝ).IsHermitian :=
    isHermitian_iff_isSymm.mpr graph.isSymm_adjMatrix
  obtain ⟨i, hi⟩ := exists_basis_index hA (-rootDepth) activeVector activeVector_eigen activeVector_ne
  have hbelow : hA.eigenvalues i < -(427 / 80 : ℝ) := by
    rw [hi]
    linarith only [depth_gt_cutoff]
  obtain ⟨hneg, hv⟩ := ratio_at_21_over_8 edge_count i hbelow
  exact ⟨hneg, hv.trans ((basis_overlap_of_active_index i hi).trans exact_overlap_value)⟩

theorem field_in_star_window : (21 / 8 : ℝ) < (90 : ℝ) / Real.sqrt (90 - 1) := by
  have h : Real.sqrt (90 - 1) < (10 : ℝ) :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 90 - 1)]
      norm_num)
  apply (lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num))).2
  have hm := mul_lt_mul_of_pos_left h (show (0 : ℝ) < 21 / 8 by norm_num)
  exact hm.trans (by norm_num)

theorem star_strict_gap :
    (45 : ℝ) - Real.sqrt 89 + 49 / 100 < BatteryPositiveField.powerRatio graph (21 / 8) := by
  have h1 : (943 / 100 : ℝ) < Real.sqrt 89 :=
    (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp (by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 89)]
      norm_num)
  have h2 : (141 : ℝ) / Real.sqrt 249 < 894 / 100 := by
    have hd : 0 < Real.sqrt 249 := Real.sqrt_pos.2 (by norm_num)
    apply (div_lt_iff₀ hd).2
    apply (sq_lt_sq₀ (by norm_num) (mul_nonneg (by norm_num) hd.le)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 249)]
    norm_num
  rw [exact_ratio.2]
  linarith only [h1, h2]

end Battery830B
