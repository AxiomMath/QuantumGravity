import QG.Scalar.Dynamics.Einstein.Fluctuations.JetQuadratic
import QG.Scalar.Fields.Returns.Laws.ScaledHistory

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet (coordinates_sub x_sub)

set_option autoImplicit false

/-- A scaled history at zero strength has zero endpoint coordinates. -/
theorem response_history_zero {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) :
    coordinates 0 (Canonical.follow e (scaled 0 d)) = 0 := by
  obtain ⟨ε, hε, _, hFamily, hZero⟩ := scaled_history_smooth e d
  exact (Canonical.SmallBranch.coordinates_congr
    (hFamily.1 0 (Metric.mem_ball_self hε) 0) (x_zero 0) hZero).trans (coordinates_zero 0)

/-- An endpoint fit with vanishing error after division by the squared
strength has the quadratic coefficient of the classical history. -/
theorem response_history_quadratic {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (d : History) {b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝[≠] 0)) {y : ℕ → Amp} (hy : ∀ᶠ n in atTop, X 0 (y n))
    (hFit : Tendsto (fun n => xNorm 0 (y n - Canonical.follow e (scaled (b n) d)) / (b n)^2)
      atTop (𝓝 0)) :
    let E := fun u => coordinates 0 (Canonical.follow e (scaled u d))
    Tendsto (fun n => ((b n)^2)⁻¹ • (coordinates 0 (y n) - b n • deriv E 0))
      atTop (𝓝 ((1/2 : ℝ) • iteratedDeriv 2 E 0)) := by
  intro E
  obtain ⟨ε, hε, _, hFamily, _⟩ := scaled_history_smooth e d
  have hb₀ : Tendsto b atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hb
  have hbNe : ∀ᶠ n in atTop, b n ≠ 0 := hb.eventually self_mem_nhdsWithin
  have hAt (u : ℝ) (hu : u ∈ Metric.ball 0 ε) : ContDiffAt ℝ 3 E u :=
    ((hFamily.2 0).contDiffAt (Metric.isOpen_ball.mem_nhds hu)).of_le (by simp)
  have hThirdCont : ContinuousAt (fun u => ‖iteratedDeriv 3 E u‖) 0 := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    exact (((hAt 0 (Metric.mem_ball_self hε)).continuousAt_iteratedFDeriv
      (k := 3) (by norm_num)).eval continuousAt_const).norm
  let K := ‖iteratedDeriv 3 E 0‖ + 1
  have hThird : ∀ᶠ u in 𝓝 (0 : ℝ), ‖iteratedDeriv 3 E u‖ < K :=
    hThirdCont.eventually_lt continuousAt_const (lt_add_of_pos_right _ zero_lt_one)
  have hGood : {u | u ∈ Metric.ball (0 : ℝ) ε ∧ ‖iteratedDeriv 3 E u‖ < K} ∈ 𝓝 0 :=
    Filter.Eventually.and (Metric.ball_mem_nhds _ hε) hThird
  obtain ⟨δ, hδ, hδSub⟩ := Metric.mem_nhds_iff.mp hGood
  have hSegment : ∀ᶠ n in atTop, ∀ u ∈ uIcc 0 (b n),
      u ∈ Metric.ball (0 : ℝ) ε ∧ ‖iteratedDeriv 3 E u‖ < K := by
    filter_upwards [hb₀.eventually (Metric.ball_mem_nhds _ hδ)] with n hn u hu
    apply hδSub
    rw [Metric.mem_ball]
    rw [Real.dist_eq, sub_zero] at hn ⊢
    exact (by simpa only [sub_zero] using abs_sub_left_of_mem_uIcc hu : |u| ≤ |b n|).trans_lt hn
  have hCost : Tendsto (fun n => K * |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using hb₀.abs.const_mul K
  have hExact := response_jet_quadratic (Y := fun _ => E) (C := fun _ => K) hbNe
    (hSegment.mono fun _ hn u hu => hAt u (hn u hu).1)
    (.of_forall fun _ => response_history_zero e d) (.of_forall fun _ => rfl)
    tendsto_const_nhds (hSegment.mono fun _ hn u hu => (hn u hu).2.le) hCost
  have hFitError : Tendsto (fun n => ((b n)^2)⁻¹ • (coordinates 0 (y n) - E (b n)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hFit
    filter_upwards [hy, hb₀.eventually (Metric.ball_mem_nhds _ hε)] with n hy' hb'
    have hX := hFamily.1 (b n) hb' 0
    change ‖((b n)^2)⁻¹ • (coordinates 0 (y n) -
      coordinates 0 (Canonical.follow e (scaled (b n) d)))‖ ≤ _
    have hInv : 0 ≤ ((b n)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
    rw [← coordinates_sub hy' hX, norm_smul, Real.norm_of_nonneg hInv, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (coordinates_norm_le_xNorm (x_sub hy' hX)) hInv
  rw [← zero_add ((1/2 : ℝ) • iteratedDeriv 2 E 0)]
  refine (hFitError.add hExact).congr' (.of_forall fun n => ?_)
  simp only [← smul_add, sub_add_sub_cancel]

end QG.Scalar.Fields
