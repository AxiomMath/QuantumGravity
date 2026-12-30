import QG.Scalar.Fields.Energy.Contact.RelativeEntryDomain
import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Cutoffs.Trial
import QG.Geometry.Constraints.Symplectic

/-! Opening charge tests for the physical Newton trials. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Scalar.Geometry
open private energyData_add from QG.Scalar.Geometry.Normalization.LabelHessian

variable {c : Constants} {x : Realized c}

/-- The actual comoving spectral map multiplies the physical energy
operator by the dilation scale, including its domain. -/
theorem newton_comoving_energy_graph (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (v y : x.H.E) :
    let U := x.energyMap.trans (x.F.scaling L).symm
    Graph x.F.energy.operator (U v) (U (L • y)) ↔
      Graph x.D.energy.operator v y := by
  intro U
  let q : ℝ → ℝ := fun e => L * e
  have hq : Measurable q := measurable_const.mul measurable_id
  let A := (marginal x.D.energy hq).spectral
  have hLaw (u : x.H.E) : x.F.energy.law (U u) = A.law u :=
    entry_comoving_energy_law x S hF hL u
  have h := (transferGraph hLaw freqMeas v (L • y)).symm
  rw [marginalGraph x.D.energy hq freqMeas] at h
  exact h.trans (by
    change Graph (x.D.energy.mult (fun e : ℝ => ((L * e : ℝ) : ℂ))) v (L • y) ↔ _
    simpa only [Complex.coe_smul] using (scaledGraph x.D.energy hL.ne' v y))

/-- The centered physical RMS at scale `L` is the centered free RMS
at scale `L²` in the actual comoving spectral frame. -/
theorem newton_opening_rms_iff_comoving (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {L : ℝ} (hL : 0 < L) (v : x.H.E) (E ε : ℝ) :
    rms x.D.energy v (L * E) (L * ε) ↔
      rms x.F.energy ((x.F.scaling L).symm (x.energyMap v)) (L ^ 2 * E) (L ^ 2 * ε) := by
  let U := x.energyMap.trans (x.F.scaling L).symm
  have hScale (y : x.H.E) : U (L • y) - (L ^ 2 * E) • U v =
      U (L • (y - (L * E) • v)) := by
    rw [smul_sub, smul_smul, map_sub]
    have he : L * (L * E) = L ^ 2 * E := by ring
    rw [he]
    congr 1
    exact ((U.toLinearEquiv.restrictScalars ℝ).map_smul (L ^ 2 * E) v).symm
  constructor
  · rintro ⟨y, hy, hN⟩
    refine ⟨U (L • y), (newton_comoving_energy_graph S hF hL v y).mpr hy, ?_⟩
    change ‖U (L • y) - (L ^ 2 * E) • U v‖ < L ^ 2 * ε
    rw [hScale, U.norm_map, norm_smul, Real.norm_of_nonneg hL.le, pow_two, mul_assoc]
    exact mul_lt_mul_of_pos_left hN hL
  · rintro ⟨a, ha, hN⟩
    let y := L⁻¹ • U.symm a
    have he : U (L • y) = a := by
      rw [show L • y = U.symm a from by
        rw [show y = L⁻¹ • U.symm a from rfl, smul_smul, mul_inv_cancel₀ hL.ne', one_smul],
        U.apply_symm_apply]
    change Graph x.F.energy.operator (U v) a at ha
    change ‖a - (L ^ 2 * E) • U v‖ < _ at hN
    rw [← he] at ha hN
    refine ⟨y, (newton_comoving_energy_graph S hF hL v y).mp ha, ?_⟩
    rw [hScale, U.norm_map, norm_smul, Real.norm_of_nonneg hL.le, pow_two, mul_assoc] at hN
    exact lt_of_mul_lt_mul_left hN hL.le

/-- Pairing the actual operator graph against the unit launch gives the
divided charge test of the Newton calibration. -/
theorem newton_launch_mean_error (w : Field x) {L E ε : ℝ} (hL : 0 < L) (z : Label)
    (h : rms x.D.energy (launch w z L) (L * E) (L * ε)) :
    |rawMean x.D.energy (launch w z L) / L - E| < ε := by
  let v := launch w z L
  have hv : ‖v‖ = 1 := by
    rw [show v = w.W (L • dilate L (amplitude c.hbar z)) x.o from rfl,
      LinearIsometryEquiv.norm_map]
    exact QG.Cutoffs.vacuumNorm x.D
  obtain ⟨y, hy, hN⟩ := h
  change Graph x.D.energy.operator v y at hy
  change ‖y - (L * E) • v‖ < _ at hN
  have hPair : (⟪v, y - (L * E) • v⟫_ℂ).re = rawMean x.D.energy v - L * E := by
    rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, Complex.sub_re,
      operatorPair hy, inner_self_eq_norm_sq_to_K, hv]
    simp [rawMean, ScalarModel.firstMoment]
  rw [show rawMean x.D.energy v / L - E = (rawMean x.D.energy v - L * E) / L by
    field_simp, abs_div, abs_of_pos hL, div_lt_iff₀ hL, mul_comm ε L, ← hPair]
  exact ((Complex.abs_re_le_norm _).trans
    (norm_inner_le_norm _ _)).trans_lt (by simpa only [hv, one_mul] using hN)

/-- Strict chart and flow entrance conditions hold on a single closed
affine segment, chosen before the RMS tolerance or the scale. -/
theorem newton_opening_closed_segment (e : Canonical.Background x) {z : Label}
    (hz : smallData x.Q.cutoff.chart.radius z)
    (hsize : xNorm 6 (energyData c z) < e.small) (a : Label) :
    ∃ d > (0 : ℝ), ∀ u ∈ Icc (-d) d,
      smallData x.Q.cutoff.chart.radius (z + u • a) ∧
        xNorm 6 (energyData c (z + u • a)) < e.small := by
  have hc : Continuous (fun u : ℝ => z + u • a) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hn : Tendsto (fun u : ℝ => z + u • a) (𝓝 0) (𝓝 z) :=
    by simpa only [zero_smul, add_zero] using hc.tendsto 0
  have hChart := hn.eventually ((QG.Geometry.smallData_open _).eventually_mem hz)
  let b (u : ℝ) := xNorm 6 (energyData c z) + |u| * xNorm 6 (energyData c a)
  have hb : Continuous b := by unfold b; fun_prop
  have hBall : ∀ᶠ u : ℝ in 𝓝 0, b u < e.small :=
    hb.continuousAt.eventually_lt_const (by simpa only [b, abs_zero, zero_mul, add_zero])
  obtain ⟨r, hr, hAll⟩ := Metric.eventually_nhds_iff.mp (hChart.and hBall)
  refine ⟨r / 2, by positivity, fun u hu => ?_⟩
  have hNear : dist u 0 < r := by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hu).trans_lt (half_lt_self hr)
  obtain ⟨hChart, hLoad⟩ := hAll hNear
  refine ⟨hChart, ?_⟩
  have hZ := Canonical.CarrierLabels.smoothLabels c z 6
  have hA := Canonical.CarrierLabels.smoothLabels c a 6
  rw [energyData_add, energyData_smul]
  exact (xNorm_add_le hZ (x_smul u hA)).trans_lt (by
    rwa [xNorm_smul u hA])

end QG.Scalar.Fields
