import BatteryOneMode
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open Matrix
open scoped BigOperators

namespace Battery830B

abbrev Core := Fin 6
abbrev Branch := Fin 84
abbrev Vertex := Core ⊕ Branch

def withinPair : Fin 6 → Core × Core :=
  ![(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]

def branchPair (b : Branch) : Core × Core :=
  Fin.addCases (motive := fun _ => Core × Core)
    (fun b : Fin 30 => withinPair ⟨b.val / 5, by omega⟩)
    (fun b : Fin 54 => (⟨b.val / 18, by omega⟩, ⟨3 + b.val / 6 % 3, by omega⟩)) b

def incidenceNat : Matrix Core Branch ℕ := fun i b =>
  if i = (branchPair b).1 ∨ i = (branchPair b).2 then 1 else 0

def incidence : Matrix Core Branch ℝ := fun i b => incidenceNat i b

def relation : Vertex → Vertex → Prop
  | .inl i, .inl j => i ≠ j
  | .inl i, .inr b => incidenceNat i b = 1
  | .inr b, .inl i => incidenceNat i b = 1
  | .inr _, .inr _ => False

instance relationDecidable : DecidableRel relation := fun i j => by
  cases i <;> cases j <;> unfold relation <;> infer_instance

def graphSum : SimpleGraph Vertex where
  Adj := relation
  symm := by
    constructor
    intro i j h
    cases i <;> cases j
    · exact Ne.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro i h
    cases i
    · exact h rfl
    · exact h

instance graphSumDecidable : DecidableRel graphSum.Adj := relationDecidable

def vertexEquiv : Vertex ≃ Fin 90 := finSumFinEquiv

def graph : SimpleGraph (Fin 90) := graphSum.comap vertexEquiv.symm

instance graphDecidable : DecidableRel graph.Adj :=
  SimpleGraph.instDecidableComapAdj vertexEquiv.symm graphSum

def contrast (i : Core) : ℝ := if i.val < 3 then 1 else -1

def coreAdj : Matrix Core Core ℝ :=
  Matrix.vecMulVec (1 : Core → ℝ) (1 : Core → ℝ) - 1

theorem adj_blocks :
    graphSum.adjMatrix ℝ = Matrix.fromBlocks coreAdj incidence incidenceᵀ 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · by_cases h : i = j <;>
      simp [SimpleGraph.adjMatrix_apply, graphSum, relation, coreAdj, h]
  · by_cases h : i = (branchPair j).1 ∨ i = (branchPair j).2 <;>
      simp [SimpleGraph.adjMatrix_apply, graphSum, relation, incidence, incidenceNat, h]
  · by_cases h : j = (branchPair i).1 ∨ j = (branchPair i).2 <;>
      simp [SimpleGraph.adjMatrix_apply, graphSum, relation, incidence, incidenceNat, h]
  · simp [SimpleGraph.adjMatrix_apply, graphSum, relation]

theorem graph_nonempty : graph.edgeSet.Nonempty := by
  refine ⟨s(vertexEquiv (.inl 0), vertexEquiv (.inl 1)), ?_⟩
  rw [SimpleGraph.mem_edgeSet]
  change relation (vertexEquiv.symm (vertexEquiv (.inl 0)))
    (vertexEquiv.symm (vertexEquiv (.inl 1)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  decide

private theorem branchPair_ne (b : Branch) : (branchPair b).1 ≠ (branchPair b).2 := by
  fin_cases b <;> decide +kernel

private theorem row_count (i : Core) : ∑ b, incidenceNat i b = 28 := by
  fin_cases i <;> decide +kernel

private theorem col_count (b : Branch) : ∑ i, incidenceNat i b = 2 := by
  have h := branchPair_ne b
  have he (i : Core) :
      incidenceNat i b = (if i = (branchPair b).1 then 1 else 0) +
        (if i = (branchPair b).2 then 1 else 0) := by
    by_cases hi : i = (branchPair b).1
    · simp [incidenceNat, hi, h]
    · simp [incidenceNat, hi]
  simp [he, Finset.sum_add_distrib]

private theorem gram_count (i j : Core) :
    (∑ b, incidenceNat i b * incidenceNat j b) =
      (if i = j then 28 else if (i.val < 3 ↔ j.val < 3) then 5 else 6) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem incidence_one : incidence *ᵥ (1 : Branch → ℝ) = (28 : ℝ) • (1 : Core → ℝ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, incidence, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast row_count i

theorem incidence_transpose_one :
    incidenceᵀ *ᵥ (1 : Core → ℝ) = (2 : ℝ) • (1 : Branch → ℝ) := by
  ext b
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Matrix.transpose_apply,
    incidence, Pi.smul_apply, smul_eq_mul]
  exact_mod_cast col_count b

theorem gram_formula :
    incidence * incidenceᵀ =
      (23 : ℝ) • (1 : Matrix Core Core ℝ) +
        (11 / 2 : ℝ) • Matrix.vecMulVec (1 : Core → ℝ) (1 : Core → ℝ) -
        (1 / 2 : ℝ) • Matrix.vecMulVec contrast contrast := by
  ext i j
  have h : (∑ b, (incidenceNat i b : ℝ) * (incidenceNat j b : ℝ)) =
      ((if i = j then 28 else if (i.val < 3 ↔ j.val < 3) then 5 else 6 : ℕ) : ℝ) := by
    exact_mod_cast gram_count i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence]
  rw [h]
  fin_cases i <;> fin_cases j <;>
    norm_num [contrast, Matrix.one_apply, Matrix.vecMulVec_apply, Matrix.smul_apply]

private theorem mulVec_rankOne {ι : Type*} [Fintype ι] (u v x : ι → ℝ) :
    Matrix.vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coreAdj_action (x : Core → ℝ) :
    coreAdj *ᵥ x = ((1 : Core → ℝ) ⬝ᵥ x) • (1 : Core → ℝ) - x := by
  rw [coreAdj, Matrix.sub_mulVec, mulVec_rankOne, Matrix.one_mulVec]

theorem shifted_nonneg_on_core_zero (w : Vertex → ℝ)
    (hw : (1 : Core → ℝ) ⬝ᵥ (w ∘ Sum.inl) = 0) :
    0 ≤ w ⬝ᵥ (graphSum.adjMatrix ℝ *ᵥ w) + (427 / 80 : ℝ) * (w ⬝ᵥ w) := by
  let x : Core → ℝ := w ∘ Sum.inl
  let y : Branch → ℝ := w ∘ Sum.inr
  have hx : (1 : Core → ℝ) ⬝ᵥ x = 0 := hw
  have hC : coreAdj *ᵥ x = -x := by rw [coreAdj_action, hx, zero_smul, zero_sub]
  have hG :
      x ⬝ᵥ ((incidence * incidenceᵀ) *ᵥ x) =
        23 * (x ⬝ᵥ x) - (1 / 2 : ℝ) * (contrast ⬝ᵥ x) ^ 2 := by
    rw [gram_formula, Matrix.sub_mulVec, Matrix.add_mulVec]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, mulVec_rankOne, hx, zero_smul, smul_zero,
      add_zero, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm x contrast]
    ring
  have hnorm : (incidenceᵀ *ᵥ x) ⬝ᵥ (incidenceᵀ *ᵥ x) =
      x ⬝ᵥ ((incidence * incidenceᵀ) *ᵥ x) := by
    rw [Matrix.dotProduct_transpose_mulVec incidence (incidenceᵀ *ᵥ x) x,
      Matrix.mulVec_mulVec]
  have hs : 0 ≤ x ⬝ᵥ (coreAdj *ᵥ x) + (427 / 80 : ℝ) * (x ⬝ᵥ x) -
      (427 / 80 : ℝ)⁻¹ * ((incidenceᵀ *ᵥ x) ⬝ᵥ (incidenceᵀ *ᵥ x)) := by
    rw [hC, dotProduct_neg, hnorm, hG]
    norm_num
    linarith only [self_dot_nonneg x, sq_nonneg (contrast ⬝ᵥ x)]
  have he : Sum.elim x y = w := by
    funext i
    cases i <;> rfl
  rw [adj_blocks, ← he]
  exact shifted_block_nonneg coreAdj incidence (427 / 80) (by norm_num) x y hs

theorem adj_transport (i j : Vertex) :
    graph.adjMatrix ℝ (vertexEquiv i) (vertexEquiv j) = graphSum.adjMatrix ℝ i j := by
  simp only [SimpleGraph.adjMatrix_apply]
  delta graph
  simp only [SimpleGraph.comap_adj, Equiv.symm_apply_apply]

theorem mulVec_transport (v : Fin 90 → ℝ) (i : Vertex) :
    (graph.adjMatrix ℝ *ᵥ v) (vertexEquiv i) =
      (graphSum.adjMatrix ℝ *ᵥ (v ∘ vertexEquiv)) i := by
  change (∑ j, graph.adjMatrix ℝ (vertexEquiv i) j * v j) = _
  rw [← vertexEquiv.sum_comp (fun j => graph.adjMatrix ℝ (vertexEquiv i) j * v j)]
  simp only [adj_transport]
  rfl

def coreSum : (Fin 90 → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Core, v (vertexEquiv (.inl i))
  map_add' u v := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem graph_shifted_nonneg (v : Fin 90 → ℝ) (hv : coreSum v = 0) :
    0 ≤ v ⬝ᵥ (graph.adjMatrix ℝ *ᵥ v) + (427 / 80 : ℝ) * (v ⬝ᵥ v) := by
  unfold dotProduct
  rw [← vertexEquiv.sum_comp (fun i => v i * (graph.adjMatrix ℝ *ᵥ v) i),
    ← vertexEquiv.sum_comp (fun i => v i * v i)]
  simp only [mulVec_transport]
  have h : (1 : Core → ℝ) ⬝ᵥ ((v ∘ vertexEquiv) ∘ Sum.inl) = 0 := by
    simpa only [dotProduct, Pi.one_apply, one_mul, Function.comp_apply] using (show (∑ i : Core, v (vertexEquiv (.inl i))) = 0 from hv)
  exact shifted_nonneg_on_core_zero (v ∘ vertexEquiv) h

end Battery830B
