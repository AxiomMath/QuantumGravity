import QG.Geometry.Hamiltonian.SolvedPlanes

/-! A single positive radius in the ambient norm for analyticity of
the weighted solution and its energy, and a quadratic potential bound.
The radius here is allowed to depend on the Sobolev order. -/

noncomputable section
open Filter Asymptotics
open scoped Topology ENNReal
namespace QG.Geometry
open ScalarModel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem analytic_quadratic {f : E → F} (ha : AnalyticAt ℝ f 0)
    (h0 : f 0 = 0) (hd : HasFDerivAt f (0 : E →L[ℝ] F) 0) :
    f =O[𝓝 0] fun y => ‖y‖ ^ 2 := by
  obtain ⟨p, hp⟩ := ha
  have h1 (y : E) : p 1 (fun _ => y) = 0 :=
    DFunLike.congr_fun (hp.hasFDerivAt.unique hd) y
  simpa only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero,
    hp.coeff_zero, h0, h1, zero_add, sub_zero] using hp.isBigO_sub_partialSum_pow 2

set_option synthInstance.maxSize 1024
variable {c : Constants} {s : ℕ}

namespace SolutionGerm

def energy (S : SolutionGerm c s) (Z : FreeData s) : ℝ :=
  adm c (readPotential (S.solve Z))

theorem laplace_decay (S : SolutionGerm c s) :
    Decay 14 (fun Z => grad2 (readPotential (S.solve Z)).u) := by
  apply ((Decay.zero 14).sub (S.bounds.scalar_source c).improved).congr
  filter_upwards [S.equations] with Z he
  exact funext fun x => by rw [he.1, Pi.zero_apply, Pi.zero_apply, zero_sub, neg_neg]

theorem energy_analytic (S : SolutionGerm c s) : AnalyticAt ℝ S.energy 0 :=
  analyticAt_const.fun_mul (S.laplace_decay.integral (by decide)).2

theorem radius (S : SolutionGerm c s) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ Z, ‖Z‖ < r →
      AnalyticAt ℝ S.solve Z ∧ AnalyticAt ℝ S.energy Z ∧
      ‖S.solve Z‖ ≤ K * ‖Z‖^2 ∧
      Equations c (readData Z) (readPotential (S.solve Z)) := by
  obtain ⟨K, hK, hk⟩ := (analytic_quadratic S.analytic S.origin S.flat).exists_pos
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp
    (S.analytic.eventually_analyticAt.and
      (S.energy_analytic.eventually_analyticAt.and (hk.bound.and S.equations)))
  refine ⟨r, K, hr, hK, fun Z hz => ?_⟩
  obtain ⟨ha, he, hbound, heq⟩ := h (y := Z) (by rwa [dist_zero_right])
  exact ⟨ha, he, by simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hbound, heq⟩

end SolutionGerm

theorem einstein_estimate (c : Constants) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (ε : ℝ), 0 < ε → ε ≤ r → ∀ z, smallData ε z →
      potentialNorm (einsteinSolve c z) ≤ ENNReal.ofReal (K * ε^2) := by
  let S := einsteinGerm c 5
  obtain ⟨r, K, hr, hK, h⟩ := S.radius
  obtain ⟨t, ht, hreg⟩ := Metric.eventually_nhds_iff.mp S.regular
  let A := 4 * orderCount 8
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (orderCount_nonneg _)
  refine ⟨min r t, A * K + 1, lt_min hr ht, by positivity, fun ε _ hε z hz => ?_⟩
  let Z := includeLabel 5 z
  have hZ : ‖Z‖ < ε := smallData_include hz
  have hZ' := lt_min_iff.mp (hZ.trans_le hε)
  have hs := hreg (y := Z) (by rw [dist_zero_right]; exact hZ'.2) z rfl
  apply (potential_le _ hs.1 hs.2.1).trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ A * (K * ε^2) := mul_le_mul_of_nonneg_left
      ((h Z hZ'.1).2.2.1.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hZ.le 2) hK.le)) hA
    _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith

end QG.Geometry
