import QG.Scalar.Laboratory.InstalledNewton
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Geometry.Dirichlet.EnergyPlanes
import QG.Scalar.Geometry.Dirichlet.SolvedCurve
import QG.Scalar.Geometry.Dirichlet.SymplecticPair
import QG.Geometry.Hamiltonian.SolvedPlanes

/-! The energy derivative in an arbitrary label direction is the initial
physical phase velocity of the same canonical flow. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate Topology

namespace QG.Scalar.Laboratory

open ScalarModel QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Fields (ellPhase ellPhase_coordinates energy_toAmp_ae)

variable {c : Constants} {x : Realized c}

private theorem pair_toAmp_right (y v : Amp) :
    pairAmp y (toAmp c v) = pairAmp (toAmp c y) v := by
  apply integral_congr_ae
  refine ae_of_all _ fun k => Finset.sum_congr rfl (fun i _ => ?_)
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

private theorem physical_phase_velocity (g : Amp) (h : Label) :
    c.hbar * ell c (amplitude c.hbar h) (vectorField g) =
      2 * (pairAmp g (energyData c h)).re := by
  change c.hbar * (2 * (pairAmp (vectorField g) (toAmp c (amplitude c.hbar h))).im) = _
  rw [pair_toAmp_right, ← Boson.realFrame_pair_congr EventuallyEq.rfl (energy_toAmp_ae c h),
    toAmp_vectorField_pair_im]
  field_simp [c.quantum.ne']

private theorem energyData_add (z w : Label) :
    energyData c (z + w) = energyData c z + energyData c w := by
  funext k
  simp only [energyData, toEnergy, weightedAmp, Boson.amplitude_add_label, Pi.add_apply, smul_add]

/-- For a supported initial load, the time derivative of the physical phase
at zero is the chart energy slope in the label direction. -/
theorem newtonFlow_hasDerivAt_zero (B : QG.Canonical.Background x) (z h : Label) {δ : ℝ}
    (hz : xNorm 6 (energyData c z) ≤ δ) (hδ : δ ∈ Ioc 0 B.small)
    (hChart : ∀ᶠ u : ℝ in 𝓝 0, smallData x.Q.cutoff.chart.radius (z + u • h)) :
    HasDerivAt (fun t => c.hbar * newtonFlowPhase B t z h)
      (deriv (fun u : ℝ => x.Q.cutoff.chart.energy (z + u • h)) 0) 0 := by
  let y := energyData c z
  let f := B.flow y
  let T := B.time / δ
  have hT : 0 < T := div_pos B.positive.2.2.1 hδ.1
  have hsolve : solves B.radius B.grad y f T :=
    (B.evolution y δ (Canonical.CarrierLabels.smoothLabels c z) hz hδ).1
  have ht : (0 : ℝ) ∈ Ioo (-T) T := ⟨neg_lt_zero.mpr hT, hT⟩
  have hb := (hsolve.2 0 (Ioo_subset_Icc_self ht)).1
  have hy := (Canonical.RegularSlices.inBall_congr hsolve.1).mp hb
  have hg := (B.strongAnalytic.descent hb hy hsolve.1).2
  have hphase := ((ellPhase c h).hasFDerivAt.comp_hasDerivAt 0
    (solves_coordinates_hasDerivAt hsolve 0 0 (Ioo_subset_Icc_self ht))).const_mul c.hbar
  have hv := vectorField_X0 (B.analytic _ hb).1
  rw [ellPhase_coordinates c h hv, physical_phase_velocity,
    Boson.realFrame_pair_congr hg EventuallyEq.rfl] at hphase
  have h_read : HasDerivAt (fun t => c.hbar * newtonFlowPhase B t z h)
      (2 * (pairAmp (B.grad y) (energyData c h)).re) 0 := by
    apply hphase.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with t ht'
    rw [newtonFlowPhase, Function.comp_apply,
      ellPhase_coordinates c h ((hsolve.2 t (Ioo_subset_Icc_self ht')).2.1 0)]
  have h_slope := (B.slope y hy (energyData c h) (Canonical.CarrierLabels.smoothLabels c h 2)).1
  have h_energy : HasDerivAt (fun u : ℝ => x.Q.cutoff.chart.energy (z + u • h))
      (2 * (pairAmp (B.grad y) (energyData c h)).re) 0 := by
    apply h_slope.congr_of_eventuallyEq
    filter_upwards [hChart, energy_ray_ball hy (Canonical.CarrierLabels.smoothLabels c h 2)] with u hu hu'
    change inBall B.radius (energyData c z + u • energyData c h) at hu'
    change x.Q.cutoff.chart.energy (z + u • h) = B.E (energyData c z + u • energyData c h)
    rw [← energyData_smul, ← energyData_add] at hu' ⊢
    exact (B.agrees _ hu hu').symm
  rw [h_energy.deriv]
  exact h_read

private def loadPlane (z h : Label) : ℝ × ℝ →ₗ[ℝ] Label where
  toFun u := u.1 • z + u.2 • h
  map_add' _ _ := by simp [add_smul]; abel
  map_smul' _ _ := by simp [mul_smul, smul_add]

/-- A fixed pair of load and read labels has the phase-slope identity
through one common two-sided neighborhood of zero loading strength. -/
theorem newtonFlow_hasDerivAt_zero_ray (B : QG.Canonical.Background x) (z h : Label) :
    ∀ᶠ a : ℝ in 𝓝 0,
      HasDerivAt (fun t => c.hbar * newtonFlowPhase B t (a • z) h)
        (deriv (fun u : ℝ => x.Q.cutoff.chart.energy (a • z + u • h)) 0) 0 := by
  have hz := Canonical.CarrierLabels.smoothLabels c z 6
  have hcont : Continuous (fun a : ℝ => |a| * xNorm 6 (energyData c z)) := by fun_prop
  have hsmall := (hcont.continuousAt (x := (0 : ℝ))).eventually_lt_const
    (show |(0 : ℝ)| * xNorm 6 (energyData c z) < B.small by simpa using B.positive.2.1)
  have hplane := QG.Geometry.smallData_plane (loadPlane z h) x.Q.cutoff.chart.radii.1
  have hline : Tendsto (fun a : ℝ => (a, (0 : ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [hsmall, hline.eventually hplane.eventually_nhds] with a ha hnear
  refine newtonFlow_hasDerivAt_zero B (a • z) h (δ := B.small) ?_ ⟨B.positive.2.1, le_rfl⟩ ?_
  · simpa only [energyData_smul, xNorm_smul a hz] using ha.le
  · have hrow : Tendsto (fun u : ℝ => (a,u)) (𝓝 0) (𝓝 (a, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact (hrow.eventually hnear).mono fun _ hu => hu

/-- The initial velocity of the signed Newton scalar readout is the same
signed average of chart energy derivatives with the exterior reference. -/
theorem newtonFlow_scalar_hasDerivAt_of_chart (B : QG.Canonical.Background x) (p q : Test) :
    ∀ᶠ a : ℝ in 𝓝 0,
      HasDerivAt (fun t => scalarSignAverage p q a (fun z h => c.hbar * newtonFlowPhase B t z h))
        (scalarSignAverage p q a (fun z h => deriv
          (fun u : ℝ => x.Q.cutoff.chart.energy (z + u • h)) 0)) 0 := by
  have hpair (i j : Bool) := newtonFlow_hasDerivAt_zero_ray B
    (fairSign i • momentumPulse p + fairSign j • momentumPulse q) (momentumPulse q)
  have href (j : Bool) := newtonFlow_hasDerivAt_zero_ray B
    (fairSign j • momentumPulse q) (momentumPulse q)
  filter_upwards [Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hpair i),
    Filter.eventually_all.mpr href] with a hp hr
  have hsum := (HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset Bool)) =>
    HasDerivAt.sum fun j (_ : j ∈ (Finset.univ : Finset Bool)) =>
      ((hp i j).sub (hr j)).const_mul (fairSign j)).div_const 4
  simpa only [scalarSignAverage, Finset.sum_apply, Pi.sub_apply, smul_add, mul_smul] using hsum

end QG.Scalar.Laboratory
