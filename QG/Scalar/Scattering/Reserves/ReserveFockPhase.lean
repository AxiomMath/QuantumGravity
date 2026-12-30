import QG.Scalar.Scattering.Reserves.ReserveRadialCoefficient

/-! The reserve profile coefficient of the actual freely evolved
Fock vector vanishes in the transverse square norm. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.CellReserve Canonical.LogMass Canonical.RadialDelay

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j n : ℕ}

private theorem reserve_time_change (c : Constants) :
    Tendsto (fun t : ℝ => -(t / c.hbar)) (cocompact ℝ) (cocompact ℝ) := by
  nth_rewrite 2 [← Metric.cobounded_eq_cocompact]
  rw [← comap_norm_atTop, tendsto_comap_iff]
  change Tendsto (fun t : ℝ => ‖-(t / c.hbar)‖) (cocompact ℝ) atTop
  simp only [norm_neg, norm_div, Real.norm_of_nonneg c.quantum.le]
  exact tendsto_norm_cocompact_atTop.atTop_div_const c.quantum

private theorem reserve_profile_phase (p : Profile c M ϑ j)
    (f : RadialProductL2 (reserveBaseMeasure n)) (t : ℝ) :
    reserveRadialCoefficient (n := n) p (productRadialPhase ϑ measurable_fst t f) 0
      =ᵐ[reserveBaseMeasure n] reserveRadialCoefficient (n := n) p f (-t) := by
  let F : RadialProductL2 (reserveBaseMeasure n) :=
    productRadialPhase ϑ measurable_fst t f
  let A (z : OccupationLogMassSpace n) :=
    F z = productRadialPhaseFactor ϑ Prod.fst t z * f z
  have hA : ∀ᵐ z ∂(reserveBaseMeasure n).prod volume, A z :=
    productRadialPhase_ae ϑ measurable_fst t f
  have hB := Measure.ae_ae_of_ae_prod (p := A) hA
  filter_upwards [hB] with z hz
  unfold reserveRadialCoefficient
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  change F (z,y) = _ at hy
  change cis (0 * _) * (_ * F (z,y)) = _
  rw [hy]
  simp only [zero_mul, cis, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    productRadialPhaseFactor, neg_mul]
  ring_nf; rfl

/-- Decay of each spin coefficient in the transverse norm for the actual Fock free group. -/
theorem reserveFockRadialCoefficient_sq_tendsto (x : Realized c) (p : Profile c M ϑ j)
    (v : x.H.E) (i : Spins (2+n)) :
    Tendsto (fun t : ℝ => ∫ z,
      ‖reserveRadialCoefficient (n := n) p (occupationFockRestLp c ϑ x.F n i (x.F.free t v)) 0 z‖ ^ 2
        ∂reserveBaseMeasure n) (cocompact ℝ) (𝓝 0) := by
  let f : RadialProductL2 (reserveBaseMeasure n) := occupationFockRestLp c ϑ x.F n i v
  refine ((reserveRadialCoefficient_sq_tendsto (n := n) p f).comp (reserve_time_change c)).congr ?_
  intro t
  rw [Function.comp_apply, occupationFockRestLp_free]
  exact integral_congr_ae ((reserve_profile_phase p f (t / c.hbar)).symm.mono
    fun z hz => congrArg (fun w : ℂ => ‖w‖ ^ 2) hz)

end QG.Scalar.Scattering
