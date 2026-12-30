import QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator
import QG.Scalar.Geometry.Radial.Mesh.RadialMomentumOverlap
import QG.Canonical.EnergyLabels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Exact scalar shell representation from the radial Hamiltonian flux. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Laboratory.PilotGrazingNewtonMargin

open private rimNewtonIntegral_support from QG.Scalar.Measurements.Survey.Apparatus.PilotRimNewtonOperator

private theorem primitive_eq_of_vanishes_above {g : ℝ → ℝ} {R t : ℝ}
    (hg : Continuous g) (hvanish : ∀ s > R, g s = 0) (ht : R ≤ t) :
    (∫ s in 0..t, g s) = ∫ s in 0..R, g s := by
  have hzero : (∫ s in R..t, g s) = 0 := by
    rw [intervalIntegral.integral_of_le ht]
    calc
      _ = ∫ s in Ioc R t, (0 : ℝ) :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs => hvanish s hs.1
      _ = 0 := integral_zero _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg.intervalIntegrable 0 R) (hg.intervalIntegrable R t), hzero, add_zero]

/-- The regular-centre and unit-end conditions fix the radial Green formula
for the conservative Hamiltonian flux with a compact source. -/
theorem rimShellFormula_of_flux {ψ f : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf : Continuous f) (hSupp : ∀ s > R, f s = 0)
    (hψ : ∀ r > 0, DifferentiableAt ℝ ψ r)
    (hψ₀ : ContinuousWithinAt ψ (Ioi 0) 0)
    (hFlux : ∀ r > 0, HasDerivAt (fun s => s ^ 2 * deriv ψ s) (-(r ^ 2 * f r)) r)
    (hCentre : Tendsto (fun s => s ^ 2 * deriv ψ s) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0))
    (hEnd : Tendsto ψ atTop (𝓝 1)) {r : ℝ} (hr : 0 ≤ r) :
    ψ r = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel r s * f s := by
  let F (t : ℝ) := ∫ s in 0..t, s ^ 2 * f s
  let G (t : ℝ) := ∫ s in 0..t, s * f s
  have hFCont : Continuous (fun s => s ^ 2 * f s) := (continuous_id.pow 2).mul hf
  have hGCont : Continuous (fun s => s * f s) := continuous_id.mul hf
  have hFDeriv (t : ℝ) : HasDerivAt F (t ^ 2 * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hFCont.intervalIntegrable 0 t)
      hFCont.aestronglyMeasurable.stronglyMeasurableAtFilter hFCont.continuousAt
  have hGDeriv (t : ℝ) : HasDerivAt G (t * f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hGCont.intervalIntegrable 0 t)
      hGCont.aestronglyMeasurable.stronglyMeasurableAtFilter hGCont.continuousAt
  have hFTail (t : ℝ) (ht : R ≤ t) : F t = F R :=
    primitive_eq_of_vanishes_above hFCont (fun s hs => by rw [hSupp s hs, mul_zero]) ht
  have hGTail (t : ℝ) (ht : R ≤ t) : G t = G R :=
    primitive_eq_of_vanishes_above hGCont (fun s hs => by rw [hSupp s hs, mul_zero]) ht
  have hSum (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun s => s ^ 2 * deriv ψ s + F s) 0 t := by
    have h := (hFlux t ht).add (hFDeriv t)
    change HasDerivAt (fun s => s ^ 2 * deriv ψ s + F s) (-(t ^ 2 * f t) + t ^ 2 * f t) t at h
    simpa only [neg_add_cancel] using h
  obtain ⟨a, ha⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hSum t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hSum t ht).deriv)
  have hRight : ∀ᶠ t : ℝ in 𝓝[Ioi 0] (0 : ℝ), t ∈ Ioi (0 : ℝ) :=
    self_mem_nhdsWithin
  have hFLim : Tendsto F (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    simpa only [F, intervalIntegral.integral_same] using
      (hFDeriv 0).continuousAt.continuousWithinAt.tendsto
  have haLim : Tendsto (fun s => s ^ 2 * deriv ψ s + F s) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hRight] with t ht
    exact (ha t ht).symm
  have hNeBot : NeBot (𝓝[Ioi (0 : ℝ)] (0 : ℝ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (by simp [closure_Ioi])
  have haZero : a = 0 :=
    tendsto_nhds_unique haLim (by simpa only [zero_add] using hCentre.add hFLim)
  have hFluxValue (t : ℝ) (ht : 0 < t) : t ^ 2 * deriv ψ t = -F t := by
    have h := ha t ht
    rw [haZero] at h
    exact eq_neg_of_add_eq_zero_left h
  let P (t : ℝ) := F t / t + (G R - G t)
  have hPDeriv (t : ℝ) (ht : 0 < t) : HasDerivAt P (deriv ψ t) t := by
    have h := ((hFDeriv t).div (hasDerivAt_id t) ht.ne').add
      ((hasDerivAt_const (x := t) (c := G R)).sub (hGDeriv t))
    change HasDerivAt P ((t ^ 2 * f t * t - F t * 1) / t ^ 2 + (0 - t * f t)) t at h
    convert h using 1
    field_simp [ht.ne']
    nlinarith only [hFluxValue t ht]
  have hPLim : Tendsto P atTop (𝓝 0) := by
    apply (show Tendsto (fun t : ℝ => F R * t⁻¹) atTop (𝓝 0) by
      simpa only [mul_zero] using
        (tendsto_inv_atTop_zero : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0)).const_mul (F R)).congr'
    filter_upwards [eventually_ge_atTop R] with t ht
    simp only [P, hFTail t ht, hGTail t ht, sub_self, add_zero, div_eq_mul_inv]
  have hDiff (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt (fun s => ψ s - P s) 0 t := by
    have h := (hψ t ht).hasDerivAt.sub (hPDeriv t ht)
    change HasDerivAt (fun s => ψ s - P s) (deriv ψ t - deriv ψ t) t at h
    simpa only [sub_self] using h
  obtain ⟨b, hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero
    (convex_Ioi (0 : ℝ)).isPreconnected
    (fun t ht => (hDiff t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hDiff t ht).deriv)
  have hbLim : Tendsto (fun s => ψ s - P s) atTop (𝓝 b) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hb t ht).symm
  have hbOne : b = 1 :=
    tendsto_nhds_unique hbLim (by simpa only [sub_zero] using hEnd.sub hPLim)
  have hPos (t : ℝ) (ht : 0 < t) :
      ψ t = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel t s * f s := by
    let L := max t R
    have htL : t ≤ L := le_max_left _ _
    have hRL : R ≤ L := le_max_right _ _
    have hC : Continuous (fun s => rimShellKernel t s * f s) :=
      (rimShellKernel_continuous.comp (continuous_const.prodMk continuous_id)).mul hf
    have hInner : (∫ s in 0..t, rimShellKernel t s * f s) = F t / t := by
      change (∫ s in 0..t, rimShellKernel t s * f s) = (∫ s in 0..t, s ^ 2 * f s) / t
      rw [intervalIntegral.integral_of_le ht.le, intervalIntegral.integral_of_le ht.le,
        div_eq_inv_mul, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      rw [rimShellKernel, abs_of_pos ht, abs_of_nonneg hs.1.le, max_eq_left hs.2]
      ring
    have hOuter : (∫ s in t..L, rimShellKernel t s * f s) = G L - G t := by
      have hAdjacent : G t + (∫ s in t..L, s * f s) = G L :=
        intervalIntegral.integral_add_adjacent_intervals
          (hGCont.intervalIntegrable 0 t) (hGCont.intervalIntegrable t L)
      rw [← hAdjacent, add_sub_cancel_left]
      rw [intervalIntegral.integral_of_le htL, intervalIntegral.integral_of_le htL]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      dsimp only
      have hsPos : 0 < s := ht.trans hs.1
      rw [rimShellKernel, abs_of_pos ht, abs_of_pos hsPos, max_eq_right hs.1.le,
        pow_two, mul_div_cancel_right₀ _ hsPos.ne']
    have hShell : (∫ s in Ioi (0 : ℝ), rimShellKernel t s * f s) = P t := by
      rw [← rimNewtonIntegral_support f (fun s hs => hSupp s (hRL.trans_lt hs)) t,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hR.trans hRL),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hC.intervalIntegrable 0 t) (hC.intervalIntegrable t L), hInner, hOuter, hGTail L hRL]
    have h := hb t ht
    rw [hbOne] at h
    rw [hShell]
    linarith only [h]
  rcases hr.eq_or_lt with h | h
  · subst r
    let T (t : ℝ) := ∫ s in Ioi (0 : ℝ), rimShellKernel t s * f s
    have hT : Continuous T := by
      have he : T = fun t => ∫ s in Icc (0 : ℝ) R, rimShellKernel t s * f s :=
        funext fun t => (rimNewtonIntegral_support f hSupp t).symm
      rw [he]
      exact continuous_parametric_integral_of_continuous (μ := volume)
        (rimShellKernel_continuous.mul (hf.comp continuous_snd)) isCompact_Icc
    have hTLim : Tendsto (fun t => 1 + T t) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (1 + T 0)) :=
      (continuous_const.add hT).continuousAt.continuousWithinAt.tendsto
    apply tendsto_nhds_unique hψ₀.tendsto
    apply hTLim.congr'
    filter_upwards [hRight] with t ht
    exact (hPos t ht).symm
  · exact hPos r h

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Geometry QG.Canonical
open QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open scoped ContDiff FourierTransform

open private norm_radialPoint_of_pos tensor_radial_form from QG.Scalar.Geometry.Radial.Evolution.RadialConstraintODE
open private radial_end from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private weightedMomentum weightedMomentum_axis weightedMomentum_smooth weightedMomentum_rotate from
  QG.Scalar.Geometry.Radial.Mesh.RadialMomentumOverlap
open private scaled_transform from QG.Canonical.EnergyLabels
open private completionProfile_continuous completionProfile_compact from
  QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingNewtonMargin

/-- In a regular radial solve with zero scalar position, the cubic momentum
flux is constant and its regular-centre value is zero. -/
private theorem regularSolve_angularMomentum_zero {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (h : regularSolve q a ψ) (hS : ScalarOnly (toEnergy units q)) (hq : radialScalar q)
    (hφ : position (toEnergy units q) sc = 0) {r : ℝ} (hr : 0 < r) :
    radialAngularMomentum q a ψ r = 0 := by
  let B (t : ℝ) := t ^ 3 * weightedMomentum q a ψ (radialPoint t) 1 1
  have hPath : ContDiff ℝ 1 radialPoint := contDiff_id.smul contDiff_const
  have hB : ContDiff ℝ 1 B :=
    (contDiff_id.pow 3).mul (((weightedMomentum_smooth h hS) 1 1).comp hPath)
  have hB₀ : B 0 = 0 := by simp [B]
  have hB' (s : ℝ) (hs : 0 < s) : HasDerivAt B 0 s := by
    have hd : HasDerivAt (fun s => s ^ 3 * radialAngularMomentum q a ψ s) 0 s := by
      simpa [hφ, partialD_zero] using (regularSolve_positive_radius_fluxes h hS hq hs).2
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [show B t = t ^ 3 * weightedMomentum q a ψ (radialPoint t) 1 1 from rfl,
      weightedMomentum_axis ht]
  obtain ⟨s, hs, hSlope⟩ := exists_deriv_eq_slope B hr hB.continuous.continuousOn
    (hB.differentiable one_ne_zero).differentiableOn
  rw [(hB' s hs.1).deriv, hB₀, sub_zero, sub_zero] at hSlope
  have hZero := (div_eq_zero_iff.mp hSlope.symm).resolve_right hr.ne'
  rw [show B r = r ^ 3 * weightedMomentum q a ψ (radialPoint r) 1 1 from rfl,
    weightedMomentum_axis hr] at hZero
  exact (mul_eq_zero.mp hZero).resolve_left (pow_ne_zero _ hr.ne')

private theorem seed_scalarOnly {χ : Test} {θ : Param} {z : Label}
    (hz : Seed units χ θ z) : ScalarOnly (energyData units z) := by
  filter_upwards with k
  intro i j
  simp [energyData, toEnergy, weightedAmp, amplitude, hz.1, hz.2.1, fourierSlice, tt, transform]

private theorem seed_radialScalar {χ : Test} (hχ : Completion χ) {θ : Param} {z : Label}
    (hz : Seed units χ θ z) : radialScalar (amplitude units.hbar z) := by
  intro k k' hk
  have hπRad (x y : Space3) (hxy : ‖x‖ = ‖y‖) : z.2.2 x = z.2.2 y := by
    rw [hz.2.2 x, hz.2.2 y, hxy, hχ.1.2.2 x y hxy]
  let T := (SchwartzMap.postcompCLM Complex.ofRealCLM z.2.2 : Space3 → ℂ)
  have hT (x y : Space3) (hxy : ‖x‖ = ‖y‖) : 𝓕 T x = 𝓕 T y := by
    let V : Space3 ≃ₗᵢ[ℝ] Space3 := (ℝ ∙ (x - y))ᗮ.reflection
    have hV : V x = y := Submodule.reflection_sub hxy
    have hComp : T ∘ V = T := funext fun p => congrArg Complex.ofReal (hπRad _ _ (V.norm_map p))
    simpa only [hComp, hV] using Real.fourier_comp_linearIsometry V T x
  have hTransform : transform z.2.2 k = transform z.2.2 k' := by
    rw [scaled_transform, scaled_transform]
    congr 1
    exact hT _ _ (by rw [norm_smul, norm_smul, hk])
  have hZero (p : Space3) : transform (0 : Space3 → ℝ) p = 0 := by simp [transform]
  simp only [amplitude, fourierSlice, sc, hz.1, hk, hTransform, Prod.snd_zero,
    FunLike.coe_zero, hZero, mul_zero, zero_add, Sum.elim_inr]

private theorem seed_position_zero {χ : Test} {θ : Param} {z : Label}
    (hz : Seed units χ θ z) : position (energyData units z) sc = 0 := by
  change (Energy.data (energyData units z)).phi = 0
  rw [Energy.data_energyData]
  simp [QG.Geometry.fields, hz.1]

/-- The regular stationary potential of the pure scalar seed has
identically zero conformally weighted momentum. -/
theorem regularSolve_seed_weightedMomentum_zero {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    (x : Space3) :
    (ψ ‖x‖ ^ 4 • spatialMomentum units (energyData units z) a x : Mat3) = 0 := by
  let q := amplitude units.hbar z
  have hS := seed_scalarOnly hz
  have hq := seed_radialScalar hχ hz
  have hφ := seed_position_zero hz
  have hAway (y : Space3) (hy : y ≠ 0) : weightedMomentum q a ψ y = 0 := by
    rw [tensor_radial_form (weightedMomentum_rotate h hS hq) (fun p => (h.2.2.1 p).2.2.1) hy,
      weightedMomentum_axis (norm_pos_iff.mpr hy),
      regularSolve_angularMomentum_zero h hS hq hφ (norm_pos_iff.mpr hy), zero_smul]
  change weightedMomentum q a ψ x = 0
  ext i j
  have he := Continuous.ext_on (dense_compl_singleton (0 : Space3))
    (((weightedMomentum_smooth h hS) i j).continuous) (continuous_const : Continuous (fun _ : Space3 => (0 : ℝ)))
    (fun y hy => by
      simpa only [Matrix.zero_apply] using congrArg (fun P : Mat3 => P i j) (hAway y hy))
  simpa only [Matrix.zero_apply] using congrFun he x

/-- The compact pure scalar seed supplies the nonlinear density in the
literal Hamiltonian shell formula in unit-end isotropic coordinates. -/
theorem regularSolve_seed_rimShellFormula {χ : Test} (hχ : Completion χ)
    {θ : Param} {z : Label} (hz : Seed units χ θ z) (hθ : 0 ≤ θ.1)
    {a : Aux} {ψ : ℝ → ℝ} (h : regularSolve (amplitude units.hbar z) a ψ)
    {r : ℝ} (hr : 0 ≤ r) :
    ψ r = 1 + ∫ s in Ioi (0 : ℝ), rimShellKernel r s *
      (θ.1 * radialSource χ θ.2 s / ψ s ^ 7) := by
  let q := amplitude units.hbar z
  have hS := seed_scalarOnly hz
  have hq := seed_radialScalar hχ hz
  let U (t : ℝ) := ψ ‖radialPoint t‖
  have hU : ContDiff ℝ 2 U := (h.2.2.2.1 2).comp (contDiff_id.smul contDiff_const)
  have hUPos (t : ℝ) : 0 < U t := (h.2.2.1 (radialPoint t)).1
  have hEq (t : ℝ) (ht : 0 < t) : U t = ψ t := by
    dsimp only [U]
    rw [norm_radialPoint_of_pos ht]
  have hEq₀ : U 0 = ψ 0 := by simp [U, radialPoint]
  have hLocal (t : ℝ) (ht : 0 < t) : U =ᶠ[𝓝 t] ψ := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact hEq s hs
  have hDerivative : Continuous (deriv U) := hU.continuous_deriv (by decide)
  have hCentreU : Tendsto (fun s : ℝ => s ^ 2 * deriv U s) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => s ^ 2 * deriv U s) :=
      (continuous_id.pow 2).mul hDerivative
    simpa only [zero_pow (by decide : 2 ≠ 0), zero_mul] using
      hc.continuousAt.continuousWithinAt.tendsto (x := (0 : ℝ)) (s := Ioi (0 : ℝ))
  have hCentre : Tendsto (fun s : ℝ => s ^ 2 * deriv ψ s) (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    apply hCentreU.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    rw [(hLocal t ht).deriv_eq]
  have hψ₀ : ContinuousWithinAt ψ (Ioi 0) 0 := by
    change Tendsto ψ (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (ψ 0))
    rw [← hEq₀]
    apply hU.continuous.continuousAt.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := (0 : ℝ))] with t ht
    exact hEq t ht
  have hEnd : Tendsto ψ atTop (𝓝 1) := radial_end h.2.2.2.2.2.1
  have hφ : position (toEnergy units q) sc = 0 := seed_position_zero hz
  have hπ : velocity (toEnergy units q) sc = (z.2.2 : Space3 → ℝ) := by
    change (Energy.data (energyData units z)).pi = _
    rw [Energy.data_energyData]
    rfl
  let f (s : ℝ) := θ.1 * radialSource χ θ.2 s / U s ^ 7
  have hSource : Continuous (radialSource χ θ.2) := by
    unfold radialSource
    exact ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 2).mul
      ((completionProfile_continuous χ).pow 2)
  have hf : Continuous f := (continuous_const.mul hSource).div (hU.continuous.pow 7)
    (fun s => pow_ne_zero _ (hUPos s).ne')
  obtain ⟨M, hM⟩ := (completionProfile_compact hχ).bddAbove
  let R := max 0 M
  have hSupp (s : ℝ) (hs : R < s) : f s = 0 := by
    have hsM : M < s := (le_max_right 0 M).trans_lt hs
    have hz₀ : completionProfile χ s = 0 := by
      by_contra hne
      exact (not_le_of_gt hsM) (hM (subset_tsupport (f := completionProfile χ) hne))
    simp [f, radialSource, hz₀]
  have hFlux (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun s => s ^ 2 * deriv ψ s) (-(t ^ 2 * f t)) t := by
    have hd := (regularSolve_positive_radius_fluxes h hS hq ht).1
    have hSeed := seed_radialSource hχ hz hθ (radialPoint t)
    rw [norm_radialPoint_of_pos ht, show units.G = 1 from rfl, mul_one] at hSeed
    rw [hφ, hπ, regularSolve_angularMomentum_zero h hS hq hφ ht] at hd
    simpa only [partialD_zero, Pi.zero_apply, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
      mul_zero, zero_mul, zero_add, add_zero, hSeed, f, hEq t ht, neg_mul] using hd
  rw [rimShellFormula_of_flux (le_max_left 0 M) hf hSupp
    (fun t ht => ((hU.differentiable (by decide)) t).congr_of_eventuallyEq (hLocal t ht).symm)
    hψ₀ hFlux hCentre hEnd hr]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  dsimp only [f]
  rw [hEq s hs]

end QG.Scalar.Laboratory.PilotGrazingNewtonMargin
