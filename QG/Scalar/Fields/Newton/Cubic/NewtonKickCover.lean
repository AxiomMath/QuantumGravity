import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningRays

/-! Uniform opening RMS on compact affine load segments. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry (energyData_smul xNorm_smul)
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian
open private opening_ball from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningRays

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The local uniform RMS estimates on the energy neighborhoods of a
compact affine segment give one eventual RMS bound for the whole segment. -/
theorem newton_kick_cover {c : Constants} {x : Realized c}
    (w : Field x) (e : Canonical.Background x) (z a : Label) {K : Set ℝ} (hK : IsCompact K)
    (hChart : ∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
      xNorm 6 (energyData c (z + u • a)) < e.small)
    {ε δ : ℝ} (hδ : 0 < δ)
    (localRms : ∀ u ∈ K, ∃ ρ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ v ∈ K,
      xNorm 2 (energyData c (z + v • a) - energyData c (z + u • a)) ≤ ρ →
      |x.Q.cutoff.chart.energy (z + v • a) - x.Q.cutoff.chart.energy (z + u • a)| ≤ δ →
      rms x.D.energy (launch w (z + v • a) L)
        (L * x.Q.cutoff.chart.energy (z + v • a)) (L * ε)) :
    ∀ᶠ L : ℝ in atTop, ∀ v ∈ K,
      rms x.D.energy (launch w (z + v • a) L)
        (L * x.Q.cutoff.chart.energy (z + v • a)) (L * ε) := by
  classical
  let Y (u : ℝ) := energyData c (z + u • a)
  let f (u : ℝ) := x.Q.cutoff.chart.energy (z + u • a)
  have hShift (u v : ℝ) : Y v - Y u = (v-u) • energyData c a := by
    simp only [Y, energyData_add, energyData_smul, sub_smul, add_sub_add_left_eq_sub]
  have hAgree (u : ℝ) (hu : u ∈ K) : e.E (Y u) = f u :=
    e.agrees _ (hChart u hu).1 (opening_ball e (hChart u hu).2)
  have hSmooth := Canonical.CarrierLabels.smoothLabels c a
  have hEnergy : ContinuousOn f K := by
    intro u hu
    let g (s : ℝ) := e.E (Y u + s • energyData c a)
    have hg : ContinuousAt g 0 :=
      (e.slope (Y u) (opening_ball e (hChart u hu).2) _ (hSmooth 2)).1.continuousAt
    have hd : Tendsto (fun v : ℝ => v-u) (𝓝[K] u) (𝓝 0) :=
      ((continuous_id.sub continuous_const).tendsto' u 0 (by simp)).mono_left nhdsWithin_le_nhds
    have h₀ : g 0 = f u := by simpa only [g, zero_smul, add_zero] using hAgree u hu
    rw [ContinuousWithinAt, ← h₀]
    refine (hg.tendsto.comp hd).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    rw [Function.comp_apply, ← hAgree v hv]
    change e.E (Y u + (v-u) • energyData c a) = e.E (Y v)
    rw [← hShift u v, add_sub_cancel]
  have hLocal (u : K) : ∃ r > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ v ∈ K,
      v ∈ Metric.ball u.val r → rms x.D.energy (launch w (z + v • a) L) (L * f v) (L * ε) := by
    obtain ⟨ρ, hρ, hRms⟩ := localRms u.val u.property
    have hNorm : ContinuousWithinAt (fun v : ℝ => |v-u.val| * xNorm 2 (energyData c a))
        K u.val := by fun_prop
    have hInput : ∀ᶠ v in 𝓝[K] u.val, xNorm 2 (Y v - Y u.val) < ρ := by
      filter_upwards [hNorm.eventually_lt_const
        (by simpa only [sub_self, abs_zero, zero_mul] using hρ)] with v hv
      rw [hShift, xNorm_smul _ (hSmooth 2)]
      exact hv
    have hValue : ∀ᶠ v in 𝓝[K] u.val, |f v - f u.val| < δ :=
      ((hEnergy u.val u.property).sub continuousWithinAt_const).abs.eventually_lt_const
        (by
          change |f u.val - f u.val| < δ
          simpa only [sub_self, abs_zero] using hδ)
    obtain ⟨r, hr, hNear⟩ :=
      Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hInput.and hValue))
    refine ⟨r, hr, hRms.mono ?_⟩
    intro L hL v hv hBall
    obtain ⟨hI, hE⟩ := hNear (Metric.mem_ball.mp hBall) hv
    exact hL v hv hI.le hE.le
  choose radius hRadius hEstimate using hLocal
  let U (u : K) := Metric.ball u.val (radius u)
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self (hRadius ⟨v, hv⟩)⟩)
  filter_upwards [(eventually_all_finset F).mpr (fun u _ => hEstimate u)] with L hL v hv
  obtain ⟨u, hu⟩ := mem_iUnion.mp (hF hv)
  obtain ⟨huF, hBall⟩ := mem_iUnion.mp hu
  exact hL u huF v hv hBall

end QG.Scalar.Fields
