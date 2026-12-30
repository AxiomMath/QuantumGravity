import QG.Scalar.Fields.Newton.Cubic.NewtonCubicPower
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicImag
import QG.Scalar.Fields.Transfers.MovingOrderedGraph
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! The exact conjugated generator on the joint core. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Fields QG.Spectral
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

/-- Additive transfer and a linear cap price give an action on the
common domain of the joint powers and a bound on the weighted form. -/
theorem broad_banded {H : Hilbert} {J : Spectrum H} (hJ : J.nonnegative)
    (G : Spectrum H) (S : Unitary H H) {d K : ℝ} (hd : 1 ≤ d) (hK : 0 ≤ K)
    (h : ∀ r : ℝ, 0 ≤ r → ∀ v, J.P (Iic r) v = v →
      ∃ z, Graph G.operator (S v) z ∧ J.P (Iic (r + d)) (S.symm z) = S.symm z ∧
        ‖z‖ ≤ K * (1 + r) * ‖v‖) :
    ∃ T : Module.End ℂ (movingEnergyCore J),
      (∀ v, Graph G.operator (S v.1) (S (T v).1)) ∧
      (∀ m : ℕ, ∃ C ≥ (0 : ℝ), movingCoreBound T m (m + 3) C) ∧
      ∀ p : ℕ, 1 ≤ p → ∃ C ≥ (0 : ℝ), ∀ (v : movingEnergyCore J) {r : ℝ},
        J.P (Iic r) v.1 = v.1 → ∀ y z, Graph (J.power p) v.1 y →
          Graph (J.power ((p : ℝ) + p)) v.1 z →
          |(⟪z, (T v).1⟫_ℂ).im| ≤ C * ‖y‖ ^ 2 := by
  let D := G.operator.domain.comap S.toLinearMap
  let U : D →ₗ[ℂ] G.operator.domain :=
    (S.toLinearMap.comp D.subtype).codRestrict G.operator.domain fun v => v.2
  let Q : D →ₗ[ℂ] H.E := S.symm.toLinearMap.comp (G.operator.toFun.comp U)
  have hQ (v : D) : Graph G.operator (S v.1) (S (Q v)) := by
    refine ⟨v.2, ?_⟩
    change G.operator (U v) = S (S.symm (G.operator (U v)))
    exact (S.apply_symm_apply _).symm
  have hSym (u v : D) : ⟪Q u, (v : H.E)⟫_ℂ = ⟪(u : H.E), Q v⟫_ℂ := by
    rw [← S.inner_map_map (Q u) v.1, ← S.inner_map_map u.1 (Q v)]
    exact symmetricPair (symmetricOfSelfAdjoint (G.real id measurable_id)) (hQ u) (hQ v)
  have hDom (r : ℝ) (hr : 0 ≤ r) (u : H.E) (hu : J.P (Iic r) u = u) : u ∈ D := by
    obtain ⟨_, hz, _, _⟩ := h r hr u hu
    exact hz.1
  have hCap (r : ℝ) (hr : 0 ≤ r) (v : D) (hv : J.P (Iic r) v.1 = v.1) :
      J.P (Iic (r + d)) (Q v) = Q v ∧ ‖Q v‖ ≤ K * (1 + r) * ‖v.1‖ := by
    obtain ⟨z, hz, hSupport, hPrice⟩ := h r hr v.1 hv
    have hEq : Q v = S.symm z :=
      S.injective ((graphUnique (hQ v) hz).trans (S.apply_symm_apply z).symm)
    simpa only [hEq, S.symm.norm_map] using And.intro hSupport hPrice
  have hPower (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (v : D) {y : H.E},
      Graph (J.power ((m + 3 : ℕ) : ℝ)) v.1 y →
      J.graphBound m (Q v) (C * ‖y‖) := by
    obtain ⟨C, hC, hBound⟩ := newton_cubic_power m d hd
    exact ⟨C * K, mul_nonneg hC hK, hBound J hJ D hDom Q hSym hK
      (fun r hr v hv => (hCap r hr v hv).1) (fun r hr v hv => (hCap r hr v hv).2)⟩
  have hCore : movingEnergyCore J ≤ D := by
    intro v hv
    let vCore : movingEnergyCore J := ⟨v, hv⟩
    let y := movingCorePower J 3 vCore
    let P (n : ℕ) := J.P (Iic (n : ℝ))
    have hFix (n : ℕ) : P n (P n v) = P n v := by
      change (J.P (Iic (n : ℝ)) * J.P (Iic (n : ℝ))) v = P n v
      rw [← J.inter _ _ measurableSet_Iic measurableSet_Iic, inter_self]
    let w (n : ℕ) : D := ⟨P n v, hDom n (Nat.cast_nonneg n) _ (hFix n)⟩
    have hProject (n : ℕ) : Graph (J.power ((3 : ℕ) : ℝ)) (P n v) (P n y) :=
      projectionGraph measurableSet_Iic (powerMeas (3 : ℕ)) (movingCorePower_graph J 3 vCore)
    obtain ⟨C, hC, hZero⟩ := hPower 0
    have hCauchy : CauchySeq (fun n => Q (w n)) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      have hC₁ : 0 < C + 1 := by linarith
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (spectrum_Iic_tendsto J y).cauchySeq
        (ε / (C + 1)) (div_pos hε hC₁)
      refine ⟨N, fun n hn j hj => ?_⟩
      obtain ⟨z, hz, hzNorm⟩ := hZero (w n - w j) (graphSub (hProject n) (hProject j))
      rw [Nat.cast_zero, powerZero] at hz
      rw [← hz, map_sub] at hzNorm
      rw [dist_eq_norm]
      refine hzNorm.trans_lt ?_
      calc
        C * ‖P n y - P j y‖ ≤ (C + 1) * dist (P n y) (P j y) := by
          rw [dist_eq_norm]
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left (hN n hn j hj) hC₁
        _ = ε := by field_simp
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hCauchy
    change S v ∈ G.operator.domain
    exact (graphLimit (G.real id measurable_id).isClosed
      ((S.continuous.tendsto v).comp (spectrum_Iic_tendsto J v))
      ((S.continuous.tendsto a).comp ha) (Eventually.of_forall fun n => hQ (w n))).1
  let R := Q.comp (Submodule.inclusion hCore)
  have hRange (v : movingEnergyCore J) : R v ∈ movingEnergyCore J := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨_, _, hb⟩ := hPower m
    obtain ⟨_, hz, _⟩ := hb (Submodule.inclusion hCore v) (movingCorePower_graph J (m + 3) v)
    exact hz.1
  let T := R.codRestrict (movingEnergyCore J) hRange
  refine ⟨T, fun v => hQ (Submodule.inclusion hCore v), ?_, ?_⟩
  · intro m
    obtain ⟨C, hC, hb⟩ := hPower m
    refine ⟨C, hC, fun v => ?_⟩
    obtain ⟨z, hz, hzNorm⟩ := hb (Submodule.inclusion hCore v) (movingCorePower_graph J (m + 3) v)
    rw [graphUnique (movingCorePower_graph J m (T v)) hz]
    exact hzNorm
  · intro p hp
    obtain ⟨C, hC, hForm⟩ := newton_cubic_imaginary_bound p hp d hd
    refine ⟨C * K, mul_nonneg hC hK, fun v r hv y z hy hz => ?_⟩
    exact hForm J hJ D Q hSym K hK hDom hCap r (Submodule.inclusion hCore v) hv y z hy hz

end QG.Scalar.Dynamics.Radiation
