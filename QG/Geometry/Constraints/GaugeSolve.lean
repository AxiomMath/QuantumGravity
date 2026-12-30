import QG.Geometry.Constraints.GaugeLift

/-! The decaying lapse and shift. The affine equation uses lapse 1
at infinity, and tests every multiplier in the weighted space. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024
variable {c : Constants} {s : ℕ} {S : SolutionGerm c s}

namespace GaugeLift
variable (G : GaugeLift S)

def correction (Z : FreeData s) : Unknown s := -(G.op Z).symm (G.unit Z)

theorem correction_zero : G.correction 0 = 0 := by
  unfold correction
  rw [G.origin, (G.op 0).symm.map_zero, neg_zero]

theorem correction_analytic : AnalyticAt ℝ G.correction 0 := by
  let A := ContinuousLinearMap.id ℝ (Sources s →L[ℝ] Unknown s)
  exact ((A.analyticAt_bilinear _).comp (G.inverse.prod G.analytic)).neg

theorem correction_flat : HasFDerivAt G.correction (0 : FreeData s →L[ℝ] Unknown s) 0 := by
  have hd := (G.inverse.differentiableAt.hasFDerivAt.clm_apply G.flat).neg
  simp only [G.origin, map_zero, ContinuousLinearMap.comp_zero, add_zero, neg_zero] at hd
  exact hd

theorem lapse_positive :
    ∀ᶠ Z in 𝓝 0, ∀ x, 0 < 1 + (readPotential (G.correction Z)).u x := by
  let F (Z : FreeData s) : BoundedField := 1 + sobValue (s+2) 0 (G.correction Z).1
  have hc : ContinuousAt F 0 := continuousAt_const.add
    ((sobValue (s+2) 0).continuous.continuousAt.comp G.correction_analytic.continuousAt.fst)
  exact eventually_positive hc (by simp [F, G.correction_zero])

theorem unique :
    ∀ᶠ Z in 𝓝 0, (readData Z).IsTT → ∀ u : Unknown s,
      PreservesGauge c (readData Z) (readPotential (S.solve Z)) (readPotential u) ↔
        u = G.correction Z := by
  obtain ⟨_, _, h⟩ := G.near
  filter_upwards [h, S.full_bracket] with Z hZ he ht u
  have hsum (i : SourceIndex) :
      sourceEval s i (G.unit Z + G.op Z u) = (S.unitSource Z + S.bracket Z u) i := by
    rw [map_add, hZ.2.2 ht, hZ.2.1, Pi.add_apply]
  unfold PreservesGauge
  rw [he]
  have hz : S.unitSource Z + S.bracket Z u = 0 ↔ G.unit Z + G.op Z u = 0 := by
    constructor
    · intro h0
      apply source_ext
      intro i
      rw [hsum, h0, map_zero]
      rfl
    · intro h0
      funext i
      rw [← hsum, h0, map_zero]
      rfl
  rw [hz, add_eq_zero_iff_eq_neg', ← (G.op Z).injective.eq_iff (a := u)
    (b := G.correction Z), correction, (G.op Z).map_neg, ContinuousLinearEquiv.apply_symm_apply]

include G in
theorem homogeneous :
    ∀ᶠ Z in 𝓝 0, ∀ u : Unknown s, S.bracket Z u = 0 ↔ u = 0 := by
  obtain ⟨_, _, h⟩ := G.near
  filter_upwards [h] with Z hZ u
  rw [← (G.op Z).injective.eq_iff (a := u) (b := 0), (G.op Z).map_zero]
  constructor
  · intro he
    exact source_ext fun i => by rw [hZ.2.1, he, map_zero]; rfl
  · intro he
    funext i
    rw [← hZ.2.1, he, map_zero]
    rfl

theorem quantitative :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ Z in 𝓝 0,
      AnalyticAt ℝ G.correction Z ∧
      AnalyticAt ℝ (fun y => (G.op y).toContinuousLinearMap) Z ∧
      AnalyticAt ℝ (fun y => (G.op y).symm.toContinuousLinearMap) Z ∧
      ‖(G.op Z).symm.toContinuousLinearMap‖ ≤ K ∧
      ‖G.correction Z‖ ≤ K * ‖Z‖^2 ∧
      (∀ u i, sourceEval s i (G.op Z u) = S.bracket Z u i) ∧
      (∀ x, 0 < 1 + (readPotential (G.correction Z)).u x) ∧
      ((readData Z).IsTT → ∀ u : Unknown s,
        PreservesGauge c (readData Z) (readPotential (S.solve Z)) (readPotential u) ↔
          u = G.correction Z) := by
  obtain ⟨B, hB, hb⟩ :=
    (analytic_quadratic G.correction_analytic G.correction_zero G.correction_flat).exists_pos
  obtain ⟨A, hA, ha⟩ := G.near
  refine ⟨max A B, lt_max_of_lt_left hA, ?_⟩
  filter_upwards [G.correction_analytic.eventually_analyticAt, G.forward.eventually_analyticAt,
    G.inverse.eventually_analyticAt, ha, hb.bound, G.lapse_positive, G.unique]
    with Z h1 h2 h3 h4 h5 h6 h7
  rw [Real.norm_of_nonneg (sq_nonneg _)] at h5
  exact ⟨h1, h2, h3, h4.1.trans (le_max_left _ _),
    h5.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)), h4.2.1, h6, h7⟩

end GaugeLift
end QG.Geometry
