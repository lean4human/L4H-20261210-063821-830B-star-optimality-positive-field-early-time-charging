import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix
open scoped BigOperators

namespace Battery830B

theorem self_dot_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem basis_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (i j : ι) :
    (⇑(hA.eigenvectorBasis i)) ⬝ᵥ (⇑(hA.eigenvectorBasis j)) =
      if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp hA.eigenvectorBasis.orthonormal) i j
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using h

theorem sublevel_index_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (t : ℝ) (L : (ι → ℝ) →ₗ[ℝ] ℝ)
    (hform : ∀ x, L x = 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x) + t * (x ⬝ᵥ x))
    {i j : ι} (hi : hA.eigenvalues i < -t) (hj : hA.eigenvalues j < -t) :
    i = j := by
  by_contra hij
  let u : ι → ℝ := ⇑(hA.eigenvectorBasis i)
  let v : ι → ℝ := ⇑(hA.eigenvectorBasis j)
  have hu : A *ᵥ u = hA.eigenvalues i • u := hA.mulVec_eigenvectorBasis i
  have hv : A *ᵥ v = hA.eigenvalues j • v := hA.mulVec_eigenvectorBasis j
  have huu : u ⬝ᵥ u = 1 := by simpa using basis_dot hA i i
  have hvv : v ⬝ᵥ v = 1 := by simpa using basis_dot hA j j
  have huv : u ⬝ᵥ v = 0 := by simpa [hij] using basis_dot hA i j
  have hvu : v ⬝ᵥ u = 0 := by rw [dotProduct_comm, huv]
  have hLu : L u ≠ 0 := by
    intro hz
    have h := hform u hz
    rw [hu, dotProduct_smul, huu, smul_eq_mul, mul_one] at h
    linarith only [hi, h]
  let a : ℝ := L v
  let b : ℝ := -(L u)
  let w := a • u + b • v
  have hwL : L w = 0 := by
    dsimp [w, a, b]
    rw [map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  have hw := hform w hwL
  have hquad : w ⬝ᵥ (A *ᵥ w) + t * (w ⬝ᵥ w) =
      (hA.eigenvalues i + t) * a ^ 2 + (hA.eigenvalues j + t) * b ^ 2 := by
    dsimp only [w]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hv]
    simp only [dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
      huu, hvv, huv, hvu, smul_eq_mul]
    ring
  have h1 := mul_nonpos_of_nonpos_of_nonneg
    (show hA.eigenvalues i + t ≤ 0 by linarith only [hi]) (sq_nonneg a)
  have h2 := mul_neg_of_neg_of_pos
    (show hA.eigenvalues j + t < 0 by linarith only [hj])
    (sq_pos_of_ne_zero (show b ≠ 0 from neg_ne_zero.mpr hLu))
  rw [hquad] at hw
  linarith only [hw, h1, h2]

theorem exists_basis_index {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (lam : ℝ) (v : ι → ℝ)
    (hv : A *ᵥ v = lam • v) (hv0 : v ≠ 0) :
    ∃ i, hA.eigenvalues i = lam := by
  have he : Module.End.HasEigenvalue A.toLin' lam :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (by simpa only [Matrix.toLin'_apply] using hv), hv0⟩
  have hs : lam ∈ spectrum ℝ A := by
    simpa only [Matrix.spectrum_toLin'] using he.mem_spectrum
  rw [hA.spectrum_real_eq_range_eigenvalues] at hs
  exact hs

theorem shifted_block_square {α β : Type*} [Fintype α] [Fintype β]
    (C : Matrix α α ℝ) (X : Matrix α β ℝ) (t : ℝ) (ht : t ≠ 0)
    (x : α → ℝ) (y : β → ℝ) :
    let w := Sum.elim x y
    let z := Xᵀ *ᵥ x
    let r := y + t⁻¹ • z
    w ⬝ᵥ (Matrix.fromBlocks C X Xᵀ 0 *ᵥ w) + t * (w ⬝ᵥ w) =
      t * (r ⬝ᵥ r) + x ⬝ᵥ (C *ᵥ x) + t * (x ⬝ᵥ x) - t⁻¹ * (z ⬝ᵥ z) := by
  dsimp only
  rw [Matrix.fromBlocks_mulVec]
  change
    Sum.elim x y ⬝ᵥ Sum.elim (C *ᵥ x + X *ᵥ y) (Xᵀ *ᵥ x + 0 *ᵥ y) +
        t * (Sum.elim x y ⬝ᵥ Sum.elim x y) = _
  simp only [Matrix.zero_mulVec, add_zero, sumElim_dotProduct_sumElim, dotProduct_add,
    add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← Matrix.dotProduct_transpose_mulVec X y x]
  simp only [dotProduct_comm (Xᵀ *ᵥ x) y]
  field_simp [ht]
  ring

theorem shifted_block_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (C : Matrix α α ℝ) (X : Matrix α β ℝ) (t : ℝ) (ht : 0 < t)
    (x : α → ℝ) (y : β → ℝ)
    (hs : 0 ≤ x ⬝ᵥ (C *ᵥ x) + t * (x ⬝ᵥ x) - t⁻¹ * ((Xᵀ *ᵥ x) ⬝ᵥ (Xᵀ *ᵥ x))) :
    let w := Sum.elim x y
    0 ≤ w ⬝ᵥ (Matrix.fromBlocks C X Xᵀ 0 *ᵥ w) + t * (w ⬝ᵥ w) := by
  dsimp only
  rw [shifted_block_square C X t ht.ne' x y]
  have hr := mul_nonneg ht.le (self_dot_nonneg (y + t⁻¹ • (Xᵀ *ᵥ x)))
  linarith only [hr, hs]

end Battery830B
