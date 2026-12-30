import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketSpin
import QG.Scalar.Scattering.SoftLimits.Packets.SoftZoom
import QG.Scalar.Scattering.SoftLimits.Packets.SoftRestMeasure
import QG.Scalar.Scattering.SoftLimits.Packets.SoftPacketRegular
import QG.Scalar.Scattering.Radial.SoftRadialPull
import QG.Scalar.Scattering.SoftLimits.Packets.SoftWeightedPull

/-! A common isometric model for the physical and limiting triple.
The half-density on the last cone cancels its a⁻⁵ packet weight.
The angular image needs only square integrability in this model. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private ae_softRadialPull_prod from QG.Scalar.Scattering.Radial.SoftRadialPull
open private weightedPull_congr_ae from QG.Scalar.Scattering.SoftLimits.Packets.SoftWeightedPull

private def logWeight (ϑ : Cutoff) (z : OccupationLogMassSpace 1) : ℝ :=
  halfDensity 3 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1

private theorem measurable_logWeight (ϑ : Cutoff) : Measurable (logWeight ϑ) := by
  unfold logWeight halfDensity momentumAt massAt
  fun_prop

/-- Invariant spin component in the common product chart, before changing the rest scale. -/
def softLogPacket (ϑ : Cutoff) : Lp ℂ 2 (occupationPacketMeasure 1) →ₗᵢ[ℂ]
    RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure 1)) :=
  softWeightedPull (ν := occupationLogMassProduct 1) (measurable_logWeight ϑ)
    (measurePreserving_occupationLogMassShell ϑ 1)

theorem softLogPacket_ae (c : Constants) (ϑ : Cutoff) {v : Sector 3}
    (hv : ∀ j, MemLp (fun k => cartesian c v k j) 2 volume) (i : Spins 3) :
    ∀ᵐ z ∂occupationLogMassProduct 1, softLogPacket ϑ (softPacketSpin c v i) z =
      (halfDensity 3 (massAt ϑ z.2) (momentumAt ϑ z.1.1 z.2).1 : ℂ) *
        v (occupationLogMassShell ϑ z) i := by
  have h := softWeightedPull_ae (ν := occupationLogMassProduct 1) (measurable_logWeight ϑ)
    (measurePreserving_occupationLogMassShell ϑ 1) (softPacketSpin c v i)
  exact h.trans (weightedPull_congr_ae (ν := occupationLogMassProduct 1) (measurable_logWeight ϑ)
    (measurePreserving_occupationLogMassShell ϑ 1) (softPacketSpin_ae c hv i))

/-- Moving base isometry, leaving the log-mass variable and total spatial momentum fixed. -/
def softChartPull {a : ℝ} (ha : 0 < a) :
    RadialProductL2 ((volume : Measure Space3).prod (occupationRestMeasure 1)) →ₗᵢ[ℂ]
      RadialProductL2 softRestBaseMeasure :=
  softRadialPull (pow_pos ha 5) (softRestDomain_measurable a) (softRestChart_preserving ha)

/-- Extend the physical observation chart to zero using the independent last-leg law. -/
def softChartImage (ϑ : Cutoff) {a : ℝ} (ha : 0 ≤ a) :
    Lp ℂ 2 (occupationPacketMeasure 1) →ₗᵢ[ℂ] RadialProductL2 softRestBaseMeasure :=
  softWeightedPull (measurable_softRestDensity ϑ a) (softRestLab_preserving ϑ ha)

set_option maxHeartbeats 550000 in
theorem softChart_zoom (c : Constants) (ϑ : Cutoff) {a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : ∀ j, MemLp (fun k => cartesian c v k j) 2 volume) (i : Spins 3) :
    softChartPull ha (softLogPacket ϑ (softPacketSpin c (softZoom a v) i)) =
      (Real.sqrt 3 : ℂ) • softChartImage ϑ ha.le (softPacketSpin c v i) := by
  let G := softPacketSpin c v i
  let F := softLogPacket ϑ (softPacketSpin c (softZoom a v) i)
  have hG : ∀ᵐ z ∂softRestBaseMeasure.prod (volume : Measure ℝ),
      softChartImage ϑ ha.le G z = (softRestDensity ϑ a z : ℂ) * v (softRestLab ϑ a z) i :=
    (softWeightedPull_ae (measurable_softRestDensity ϑ a) (softRestLab_preserving ϑ ha.le) G).trans
      (weightedPull_congr_ae (measurable_softRestDensity ϑ a) (softRestLab_preserving ϑ ha.le)
        (softPacketSpin_ae c hv i))
  have hF := ae_softRadialPull_prod (pow_pos ha 5) (softRestDomain_measurable a)
    (softRestChart_preserving ha) (softLogPacket_ae c ϑ (softZoom_memLp c ha hv) i)
  change softChartPull ha F = (Real.sqrt 3 : ℂ) • softChartImage ϑ ha.le G
  apply Lp.ext
  filter_upwards [hF, hG, Lp.coeFn_smul (Real.sqrt 3 : ℂ) (softChartImage ϑ ha.le G),
    softRadialPull_ae (pow_pos ha 5) (softRestDomain_measurable a) (softRestChart_preserving ha) F]
    with z hf hg hs hd
  change softRadialPull (pow_pos ha 5) (softRestDomain_measurable a) (softRestChart_preserving ha) F z = _
  rw [hd,hs,Pi.smul_apply,hg,softRestDensity]
  by_cases hz : z.1 ∈ softRestDomain a
  · rw [ite_eq_left hz,ite_eq_left hz]
    have he : occupationLogMassShell ϑ (n := 1) (softRestChart a z.1,z.2) =
        softRecoilShell a (softRestLab ϑ a z) := (softRestLab_shell ϑ ha z).symm
    specialize hf hz
    change F (softRestChart a z.1,z.2) = _ at hf
    rw [hf,he,softZoom_value ha]
    change ((a^5 : ℝ) : ℂ) * ((halfDensity 3 (massAt ϑ z.2)
        (momentumAt ϑ z.1.1 z.2).1 : ℂ) * _) = _
    rw [mul_left_comm,← mul_assoc ((a^5 : ℝ) : ℂ),← Complex.ofReal_mul,
      mul_div_cancel₀ _ (pow_pos ha 5).ne',smul_eq_mul,mul_left_comm]
  · simp [hz]

private theorem softChartImage_tendsto (ϑ : Cutoff) {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hlim : Tendsto a atTop (𝓝 0)) (f : Lp ℂ 2 (occupationPacketMeasure 1)) :
    Tendsto (fun n => softChartImage ϑ (ha n).le f) atTop
      (𝓝 (softChartImage ϑ (le_refl (0 : ℝ)) f)) := by
  let := softPacketMeasure_regular
  refine softWeightedPull_tendsto (measurable_softRestDensity ϑ 0)
    (softRestLab_preserving ϑ le_rfl) (fun n => measurable_softRestDensity ϑ (a n))
    (fun n => softRestLab_preserving ϑ (ha n).le) ?_
    (fun z => (softRestLab_limit ϑ z).comp hlim) f
  intro z
  refine tendsto_const_nhds.congr' ?_
  have hz := (softRestDomain_eventually z.1).self_of_nhds
  filter_upwards [hlim.eventually (softRestDomain_eventually z.1)] with n hn
  simp only [softRestDensity,ite_eq_left hn,ite_eq_left hz]

/-- Strong convergence on moving dual tests with no screening or smoothness required. -/
theorem softChart_zoom_tendsto (c : Constants) (ϑ : Cutoff)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hlim : Tendsto a atTop (𝓝 0))
    {v : ℕ → Sector 3} {u : Sector 3}
    (hv : ∀ᶠ n in atTop, ∀ i, MemLp (fun k => cartesian c (v n) k i) 2 volume)
    (hu : ∀ i, MemLp (fun k => cartesian c u k i) 2 volume)
    (hconv : Tendsto (fun n => normSector (cartesian c (v n - u))) atTop (𝓝 0))
    (i : Spins 3) :
    Tendsto (fun n => softChartPull (ha n)
      (softLogPacket ϑ (softPacketSpin c (softZoom (a n) (v n)) i))) atTop
        (𝓝 ((Real.sqrt 3 : ℂ) • softChartImage ϑ (le_refl (0 : ℝ)) (softPacketSpin c u i))) := by
  let G := softPacketSpin c u i
  have hm := softPacketSpin_tendsto c hv hu hconv i
  have hd : Tendsto (fun n => softChartImage ϑ (ha n).le (softPacketSpin c (v n) i) -
      softChartImage ϑ (ha n).le G) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [← map_sub, LinearIsometry.norm_map]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hm
  have h := hd.add (softChartImage_tendsto ϑ ha hlim G)
  simp only [sub_add_cancel,zero_add] at h
  apply (h.const_smul (Real.sqrt 3 : ℂ)).congr'
  filter_upwards [hv] with n hn
  exact (softChart_zoom c ϑ (ha n) hn i).symm

end QG.Scalar.Scattering
