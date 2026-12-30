import QG.Scalar.Laboratory.NewtonOpeningMean
import QG.Scalar.Fields.Energy.Contact.RelativeEntryDomain

/-! The divided spectral mean and quadratic operator-domain bills for displacements. -/

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Boson
open QG.Scalar.Geometry (energyData_smul xNorm_smul)

variable {c : Constants} {x : Realized c} {w : Field x}
variable {e : QG.Canonical.Background x}

/-- The opening graph at the base label, including the zero label. -/
theorem newton_opening_rms_of_kicks (kicks : NewtonKicks w e) (z : Label)
    (hz : smallData x.Q.cutoff.chart.radius z) (hsize : xNorm 6 (energyData c z) < e.small) :
    ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
      rms x.D.energy (launch w z L) (L * x.Q.cutoff.chart.energy z) (L * ε) := by
  obtain ⟨d, hd, h⟩ := kicks z hz hsize 0
  intro ε hε
  filter_upwards [h ε hε] with L hL
  simpa only [zero_smul, add_zero] using
    hL 0 ⟨neg_nonpos.mpr hd.le, hd.le⟩

private theorem newton_small_ray (z : Label) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, smallData x.Q.cutoff.chart.radius (a • z) ∧
      xNorm 6 (energyData c (a • z)) < e.small := by
  have hsmall := QG.Geometry.smallData_plane (QG.Geometry.rayLabel z) x.Q.cutoff.chart.radii.1
  have hlim : Tendsto (fun a : ℝ => |a| * xNorm 6 (energyData c z)) (𝓝[>] 0) (𝓝 0) := by
    have habs : Tendsto (fun a : ℝ => |a|) (𝓝[>] 0) (𝓝 (|0| : ℝ)) :=
      continuous_abs.continuousAt.continuousWithinAt
    simpa only [abs_zero, zero_mul] using habs.mul_const (xNorm 6 (energyData c z))
  filter_upwards [hsmall.filter_mono nhdsWithin_le_nhds,
    hlim.eventually_lt_const e.positive.2.1] with a hchart hsize
  refine ⟨hchart, ?_⟩
  rwa [energyData_smul, xNorm_smul _ (QG.Canonical.CarrierLabels.smoothLabels c z 6)]

private theorem newton_mean_of_rms {z : Label} {L m δ : ℝ}
    (hrms : rms x.D.energy (launch w z L) m δ) :
    launch w z L ∈ x.D.energy.operator.domain ∧
      |rawMean x.D.energy (launch w z L) - m| < δ := by
  let v := launch w z L
  have hv : ‖v‖ = 1 := by
    dsimp only [v, launch]
    rw [LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm x.D
  obtain ⟨y, hy, hnorm⟩ := hrms
  have hc : (⟪v, m • v⟫_ℂ).re = m := by
    rw [← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
    simp
  refine ⟨hy.choose, ?_⟩
  change |rawMean x.D.energy v - m| < δ
  have hpair : (⟪v, y⟫_ℂ).re = rawMean x.D.energy v := QG.Spectral.operatorPair hy
  rw [← hpair, ← hc, ← Complex.sub_re, ← inner_sub_right]
  exact ((Complex.abs_re_le_norm _).trans
    (by simpa only [hv, one_mul] using norm_inner_le_norm v (y - m • v))).trans_lt hnorm

/-- The divided spectral mean converges at fixed strength, on every ray. -/
theorem newton_ray_energy_limit_of_kicks (kicks : NewtonKicks w e) (z : Label) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      Tendsto (fun L : ℝ => rawMean x.D.energy (launch w (a • z) L) / L)
        atTop (𝓝 (x.Q.cutoff.chart.energy (a • z))) := by
  filter_upwards [newton_small_ray (e := e) z] with a ha
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    newton_opening_rms_of_kicks kicks (a • z) ha.1 ha.2 ε hε] with L hL hRms
  rw [dist_eq_norm, Real.norm_eq_abs, div_sub' hL.ne',
    abs_div, abs_of_pos hL, div_lt_iff₀ hL, mul_comm ε L]
  exact (newton_mean_of_rms (w := w) hRms).2

private theorem newton_ray_bill (kicks : NewtonKicks w e) (z : Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      launch w (a • z) L ∈ x.D.energy.operator.domain ∧
        rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2 := by
  let C := x.Q.cutoff.chart
  let F := QG.Geometry.freeEnergy z
  obtain ⟨K, hK⟩ := QG.Geometry.energy_ray_remainder C z
  have hA : ∀ᶠ a : ℝ in 𝓝[>] 0, |a| < 1 :=
    (continuous_abs.continuousAt (x := (0 : ℝ))).continuousWithinAt.eventually_lt_const
      (by simp)
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  refine ⟨|F| + |K| + 1, by positivity, ?_⟩
  filter_upwards [newton_small_ray (e := e) z, hK.filter_mono nhdsWithin_le_nhds, hA, hpos]
    with a ha hrem hsmall hap
  have hE : C.energy (a • z) ≤ (|F| + |K|) * a^2 := by
    have hpow : |a|^3 ≤ a^2 := by
      rw [pow_succ, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) hsmall.le
    have hh : C.energy (a • z) - a^2 * F ≤ |K| * a^2 :=
      ((le_abs_self _).trans hrem).trans
        ((mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hpow (abs_nonneg K)))
    linarith [mul_le_mul_of_nonneg_left (le_abs_self F) (sq_nonneg a)]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    newton_opening_rms_of_kicks kicks (a • z) ha.1 ha.2 (a^2) (sq_pos_of_pos hap)]
    with L hL hRms
  obtain ⟨hd, hmean⟩ := newton_mean_of_rms (w := w) hRms
  refine ⟨hd, ?_⟩
  have hupper := (le_abs_self _).trans hmean.le
  have hchart := mul_le_mul_of_nonneg_left hE hL.le
  change rawMean x.D.energy (launch w (a • z) L) - L * C.energy (a • z) ≤ L * a^2 at hupper
  linarith only [hupper, hchart]

private theorem finite_newton_ray_bill (bill : ∀ z : Label,
      ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
        launch w (a • z) L ∈ x.D.energy.operator.domain ∧
          rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2)
    {ι : Type*} [Fintype ι] (z : ι → Label) :
    ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
      ∀ i, let v := launch w (a • z i) L
        v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B * L * a^2 := by
  choose K hK hbill using fun i => bill (z i)
  refine ⟨1 + ∑ i, K i, by linarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => (hK i).le)], ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbill] with a ha
  filter_upwards [Filter.eventually_all.mpr ha, eventually_ge_atTop (0 : ℝ)] with L hL hpos i
  have hi := Finset.single_le_sum (f := K) (fun j _ => (hK j).le) (Finset.mem_univ i)
  exact ⟨(hL i).1, (hL i).2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hi]) hpos) (sq_nonneg _))⟩

private def openingLabels (p q f : Test) (i j : Bool) : List Label :=
  [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
    fairSign i • momentumPulse p + fairSign j • momentumPulse q]

/-- One quadratic bill for all four kinds of Newton launch, including the
unpaired inner momentum pulse and both signs of the reference pulse. -/
theorem newton_charge_of_ray_bills (bill : ∀ z : Label,
      ∃ B > (0 : ℝ), ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
        launch w (a • z) L ∈ x.D.energy.operator.domain ∧
          rawMean x.D.energy (launch w (a • z) L) ≤ B * L * a^2) (p q f : Test) :
    ∃ B > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ᶠ L : ℝ in atTop,
      ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
        fairSign i • momentumPulse p + fairSign j • momentumPulse q],
        let v := launch w (y.1 • z) L
        v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B * L * y.1^2 := by
  let z (i : Bool × Bool × Fin 4) : Label := (openingLabels p q f i.1 i.2.1).get i.2.2
  obtain ⟨B, hB, hb⟩ := finite_newton_ray_bill bill z
  have hAny : ∀ᶠ t : ℝ in 𝓝[>] 0, True := Eventually.of_forall fun _ => trivial
  refine ⟨B, hB, (hb.prod_mk hAny).mono fun y hy => hy.1.mono fun L hL i j v hv => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (show v ∈ openingLabels p q f i j from hv)
  exact hL (i,j,k)

/-- The short affine RMS estimate gives the simultaneous Newton bill. -/
theorem newton_charge_of_kicks (kicks : NewtonKicks w e) (p q f : Test) :
    ∃ B > (0 : ℝ), ∀ᶠ y : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ᶠ L : ℝ in atTop,
      ∀ i j, ∀ z ∈ [momentumPulse p, configPulse f, fairSign j • momentumPulse q,
        fairSign i • momentumPulse p + fairSign j • momentumPulse q],
        let v := launch w (y.1 • z) L
        v ∈ x.D.energy.operator.domain ∧ rawMean x.D.energy v ≤ B * L * y.1^2 :=
  newton_charge_of_ray_bills (newton_ray_bill kicks) p q f

/-- On the assigned fitted field, every positive-scale launch has the
full energy operator domain, independently of the opening RMS limit. -/
theorem newton_launch_operator_domain {f : Factors x} (hf : Assigned x f)
    (A : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary S b) (z : Label) {L : ℝ} (hL : 0 < L) :
    launch w z L ∈ x.D.energy.operator.domain := by
  rw [← QG.Spectral.powerOneDomain]
  exact Fields.relativeEntry_assigned_energy_domain hf w A S b hBoundary hL z zero_le_one

end QG.Scalar.Laboratory
