import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint

/-! The physical analytic gradient of the selected stationary energy
after pullback by the canonical inverse shear. -/

noncomputable section
open Filter MeasureTheory Metric
open scoped Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.SmallBranch Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private trialAmplitude_x_zero from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinColumns
open private trialEinsteinStrongAdjointRiesz from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjoint
open private trialFreeColumnEnergy_analytic from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinTaylor

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace

private def trialScreen : Phase →L[ℝ] E := freeProjection.codRestrict freeSpace freeProjection_mem

private theorem trialScreen_physical {y : Amp} (hy : X 2 y) :
    trialScreen (coordinates 2 y) = trialStrongPoint hy :=
  Subtype.ext (freeProjection_eq hy)

private def restrictBilinear (B : Phase →L[ℝ] Phase →L[ℝ] Phase) : E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E Phase E) trialScreen) ∘L
    B.bilinearComp freeSpace.subtypeL freeSpace.subtypeL

private def shear (c : Constants) : E →L[ℝ] E →L[ℝ] E :=
  restrictBilinear (trialEinsteinStrongShear c)

private def shearAdjoint (c : Constants) : E →L[ℝ] E →L[ℝ] E :=
  restrictBilinear (trialEinsteinStrongAdjoint c)

private theorem shear_apply (c : Constants) {z v : Amp} (hz : X 2 z) (hv : X 2 v) :
    let S := trialEinsteinStrongRiesz c (trialStrongWhiteInput (coordinates 2 z))
      (trialStrongWhiteInput (coordinates 2 v))
    shear c (trialStrongPoint hz) (trialStrongPoint hv) =
      trialStrongPoint (trialEnergyConfiguration_X S) := by
  dsimp only
  change trialScreen (trialConfigurationCoordinates _) = _
  rw [← trialEnergyConfiguration_coordinates]
  exact trialScreen_physical _

private theorem shearAdjoint_pair_physical (c : Constants) {z g v : Amp}
    (hz : X 2 z) (hg : X 2 g) (hv : X 2 v) :
    trialWeakPhasePair (shearAdjoint c (trialStrongPoint hz) (trialStrongPoint hg)) (trialStrongPoint hv) =
      trialWeakPhasePair (trialStrongPoint hg)
        (shear c (trialStrongPoint hz) (trialStrongPoint hv) +
          shear c (trialStrongPoint hv) (trialStrongPoint hz)) := by
  let R := trialEinsteinStrongAdjointRiesz c (coordinates 2 z) (coordinates 2 g)
  obtain ⟨hX, hC, hP⟩ := trialEinsteinStrongAdjoint_physical c (z := z) hg hv
  have hA : shearAdjoint c (trialStrongPoint hz) (trialStrongPoint hg) = trialStrongPoint hX := by
    change trialScreen (trialEinsteinStrongAdjoint c (coordinates 2 z) (coordinates 2 g)) = _
    rw [← hC]
    exact trialScreen_physical hX
  rw [hA, map_add, shear_apply c hz hv, shear_apply c hv hz]
  rw [trialWeakPhasePair_physical hX hv]
  change 2 * (pairAmp (Complex.I • trialEnergyConfiguration R) v).re = _
  simp only [trialWeakPhasePair_physical, pair_re_swap g]
  dsimp only [R]
  rw [hP, mul_add]

private theorem shearAdjoint_pair (c : Constants) (z g v : E) :
    trialWeakPhasePair (shearAdjoint c z g) v =
      trialWeakPhasePair g (shear c z v + shear c v z) := by
  obtain ⟨z', hz, hz'⟩ := freeSpace_realize z.property
  obtain ⟨g', hg, hg'⟩ := freeSpace_realize g.property
  obtain ⟨v', hv, hv'⟩ := freeSpace_realize v.property
  simpa only [show trialStrongPoint hz = z from Subtype.ext hz',
    show trialStrongPoint hg = g from Subtype.ext hg',
    show trialStrongPoint hv = v from Subtype.ext hv'] using shearAdjoint_pair_physical c hz hg hv

private def inverseShear (c : Constants) (z : E) : E := z - shear c z z

private theorem inverseShear_analytic (c : Constants) : AnalyticAt ℝ (inverseShear c) 0 := by
  exact analyticAt_id.sub (((shear c).analyticAt_bilinear (0, 0)).comp
    (f := fun z : E => (z, z)) (analyticAt_id.prod analyticAt_id))

private theorem inverseShear_apply (c : Constants) {y : Amp} (hy : X 2 y) :
    inverseShear c (trialStrongPoint hy) =
      trialStrongPoint (trialEinsteinInverse_coordinates c hy).1 := by
  rw [inverseShear, shear_apply]
  apply Subtype.ext
  change coordinates 2 y - coordinates 2 (trialEnergyConfiguration _) =
    coordinates 2 (trialEinsteinInverse c y)
  rw [(trialEinsteinInverse_coordinates c hy).2, trialEnergyConfiguration_coordinates]
  rfl

private theorem inverseShear_hasFDerivAt (c : Constants) (z : E) :
    HasFDerivAt (inverseShear c) (.id ℝ E - (shear c z + (shear c).flip z)) z := by
  exact (hasFDerivAt_id z).sub ((shear c).hasFDerivAt.clm_apply (hasFDerivAt_id z))

private def coordinateGradient {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    (z : E) : E := trialScreen (physicalRiesz (G.load z))

private theorem coordinateGradient_at {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B)
    {y : Amp} (hy : X 2 y) : coordinateGradient G (trialStrongPoint hy) = trialStrongPoint (G.grad_X y) := by
  change trialScreen (physicalRiesz (G.load (coordinates 2 y))) = _
  rw [← coordinates_loadAmplitude]
  exact trialScreen_physical (G.grad_X y)

private theorem coordinateGradient_analytic {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    AnalyticAt ℝ (coordinateGradient G) 0 := by
  have h := G.analytic 0 (mem_ball_self G.positive)
  apply ((trialScreen ∘L physicalRiesz).analyticAt _).comp
    (f := G.load ∘ freeSpace.subtypeL)
  exact h.comp_of_eq (freeSpace.subtypeL.analyticAt 0) (map_zero _)

private theorem coordinateGradient_vacuum {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    coordinateGradient G 0 = 0 := by
  have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  have hg := (strongVacuum (c := c) (E := B.E) (grad := G.grad) G.positive (G.grad_X 0)
    (fun z hz hy => B.agrees z hz ⟨hy.1, hy.2.trans_le G.subset⟩)
    (fun z => G.slope h0 (Canonical.CarrierLabels.smoothLabels c z 2))).2
  have he : trialStrongPoint h0.1 = 0 := Subtype.ext (coordinates_zero 2)
  rw [← he, coordinateGradient_at]
  exact Subtype.ext (coordinates_congr (G.grad_X 0) (x_zero 2) hg)

private theorem coordinateGradient_deriv {c : Constants} {B : StationaryEnergy c} (G : PhaseGradient B) :
    HasFDerivAt (coordinateGradient G) (.id ℝ E) 0 := by
  let P := physicalRiesz ∘ G.load
  have hP : AnalyticAt ℝ P 0 :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (mem_ball_self G.positive))
  have hp : HasFDerivAt P (fderiv ℝ P 0) (freeSpace.subtypeL (0 : E)) := by
    rw [map_zero]
    exact hP.differentiableAt.hasFDerivAt
  have h : HasFDerivAt (coordinateGradient G)
      (trialScreen.comp ((fderiv ℝ P 0).comp freeSpace.subtypeL)) 0 :=
    trialScreen.hasFDerivAt.comp (0 : E) (hp.comp (0 : E) freeSpace.subtypeL.hasFDerivAt)
  have hl : trialScreen.comp ((fderiv ℝ P 0).comp freeSpace.subtypeL) = .id ℝ E := by
    ext v : 1
    obtain ⟨v', hv, hv'⟩ := freeSpace_realize v.property
    have h0 : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
    have hlin := G.coordinates_linearization h0 v'
    rw [coordinates_zero 2] at hlin
    change trialScreen (fderiv ℝ P 0 (v : Phase)) = v
    rw [← hv', ← hlin, coordinates_congr (G.linearization_X 0 v') hv (G.linearization_zero v' hv)]
    exact (trialScreen_physical hv).trans (Subtype.ext hv')
  rwa [hl] at h

private def correctedGradient {c : Constants} (G : PhaseGradient (einsteinStationary c)) (z : E) : E :=
  let p := coordinateGradient G (inverseShear c z)
  p - shearAdjoint c z p - z

private theorem correctedGradient_analytic {c : Constants} (G : PhaseGradient (einsteinStationary c)) :
    AnalyticAt ℝ (correctedGradient G) 0 := by
  have hp : AnalyticAt ℝ (coordinateGradient G ∘ inverseShear c) 0 :=
    (coordinateGradient_analytic G).comp_of_eq (inverseShear_analytic c) (by simp [inverseShear])
  have ha := ((shearAdjoint c).analyticAt_bilinear
    (0, (coordinateGradient G ∘ inverseShear c) 0)).comp
    (f := fun z : E => (z, (coordinateGradient G ∘ inverseShear c) z))
    (analyticAt_id.prod hp)
  exact (hp.sub ha).sub analyticAt_id

private theorem correctedGradient_vacuum {c : Constants} (G : PhaseGradient (einsteinStationary c)) :
    correctedGradient G 0 = 0 := by simp [correctedGradient, inverseShear, coordinateGradient_vacuum]

set_option backward.isDefEq.respectTransparency false in
private theorem correctedGradient_linearization {c : Constants} (G : PhaseGradient (einsteinStationary c)) :
    fderiv ℝ (correctedGradient G) 0 = 0 := by
  let p := coordinateGradient G ∘ inverseShear c
  have hq₀ : inverseShear c 0 = 0 := by simp [inverseShear]
  have hp₀ : p 0 = 0 := by simp [p, hq₀, coordinateGradient_vacuum]
  have hq := inverseShear_hasFDerivAt c 0
  have hp : HasFDerivAt p (.id ℝ E) 0 := by
    have hC : HasFDerivAt (coordinateGradient G) (.id ℝ E) (inverseShear c 0) := by
      rw [hq₀]
      exact coordinateGradient_deriv G
    have h := hC.comp (0 : E) hq
    simpa [p] using h
  have hA : HasFDerivAt (fun t : E => shearAdjoint c t (p t)) (0 : E →L[ℝ] E) 0 := by
    have h := (shearAdjoint c).hasFDerivAt.clm_apply hp
    have hS : shearAdjoint c (0 : E) = 0 := map_zero (shearAdjoint c)
    have hF : (shearAdjoint c).flip (0 : E) = 0 := map_zero (shearAdjoint c).flip
    rw [hp₀, hS, hF, ContinuousLinearMap.zero_comp, add_zero] at h
    exact h
  have he : HasFDerivAt (correctedGradient G) (0 : E →L[ℝ] E) 0 := by
    change HasFDerivAt (p - (fun t : E => shearAdjoint c t (p t)) - id) (0 : E →L[ℝ] E) 0
    simpa only [sub_zero, sub_self] using (hp.sub hA).sub (hasFDerivAt_id (0 : E))
  exact he.fderiv

private theorem weakPair_symmetric (u v : E) : trialWeakPhasePair u v = trialWeakPhasePair v u := by
  let Q := phaseEquiv.symm.toContinuousLinearMap ∘L trialDeweightCoordinates ∘L freeSpace.subtypeL
  change 2 * ⟪Q u, Q v⟫_ℝ = 2 * ⟪Q v, Q u⟫_ℝ
  rw [real_inner_comm]

private def strongFree (z : E) : ℝ :=
  trialFreeColumnEnergy (trialDeweightCoordinates (z : Phase))

private theorem strongFree_hasFDerivAt (z : E) :
    HasFDerivAt strongFree (trialWeakPhasePair z) z := by
  have he (v : E) : strongFree v = (2 : ℝ)⁻¹ * trialWeakPhasePair v v := by
    let q := phaseEquiv.symm (trialDeweightCoordinates (v : Phase))
    change trialFreeColumnEnergy (trialDeweightCoordinates (v : Phase)) = 2⁻¹ * (2 * ⟪q, q⟫_ℝ)
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
    change trialFreeColumnEnergy (trialDeweightCoordinates (v : Phase)) =
      2⁻¹ * (2 * ∑ a, ‖trialDeweightCoordinates (v : Phase) a‖ ^ 2)
    rw [trialFreeColumnEnergy]
    ring
  have hd := (trialWeakPhasePair.hasFDerivAt.clm_apply (hasFDerivAt_id z)).const_mul ((2 : ℝ)⁻¹)
  have hmap : (2 : ℝ)⁻¹ • (trialWeakPhasePair z ∘L ContinuousLinearMap.id ℝ E +
      trialWeakPhasePair.flip (id z)) = trialWeakPhasePair z := by
    ext v
    simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul, id_eq, weakPair_symmetric v z]
    ring
  have hfun : strongFree = fun v => (2 : ℝ)⁻¹ * trialWeakPhasePair v (id v) := funext he
  rw [hfun]
  simpa only [hmap] using hd

private theorem physicalRemainder_eq (c : Constants) :
    trialEinsteinPhysicalRemainder c = fun z => (einsteinStationary c).e (inverseShear c z) - strongFree z := by
  funext z
  obtain ⟨y, hy, he⟩ := freeSpace_realize z.property
  rw [← show trialStrongPoint hy = z from Subtype.ext he, inverseShear_apply c hy]
  change (einsteinStationary c).e
    (coordinates 2 y - trialEinsteinStrongShear c (coordinates 2 y) (coordinates 2 y)) -
      strongFree (trialStrongPoint hy) =
    (einsteinStationary c).e (coordinates 2 (trialEinsteinInverse c y)) - strongFree (trialStrongPoint hy)
  rw [(trialEinsteinInverse_coordinates c hy).2]

private theorem correctedGradient_agrees {c : Constants} (G : PhaseGradient (einsteinStationary c)) :
    fderiv ℝ (trialEinsteinPhysicalRemainder c) =ᶠ[𝓝 0] trialWeakPhasePair ∘ correctedGradient G := by
  let Q := inverseShear c
  let C := Real.sqrt (Fintype.card Component)
  have hsmall : ∀ᶠ z : E in 𝓝 0, C * ‖Q z‖ < G.radius := by
    have hc : ContinuousAt (fun z : E => C * ‖Q z‖) 0 :=
      continuousAt_const.mul (inverseShear_analytic c).continuousAt.norm
    have ht : Tendsto (fun z : E => C * ‖Q z‖) (𝓝 0) (𝓝 0) := by
      simpa only [Q, inverseShear, map_zero, zero_sub, neg_zero, norm_zero, mul_zero] using hc.tendsto
    exact ht.eventually_lt_const G.positive
  filter_upwards [hsmall] with z hz
  obtain ⟨y, hy, hey⟩ := freeSpace_realize (Q z).property
  have hyB : inBall G.radius y := by
    refine ⟨hy, ?_⟩
    apply (xNorm_le_coordinates hy).trans_lt
    rw [hey]
    exact hz
  have he : trialStrongPoint hy = Q z := Subtype.ext hey
  have hgrad : (fderiv ℝ (einsteinStationary c).e (Q z)).comp freeSpace.subtypeL =
      trialWeakPhasePair (coordinateGradient G (Q z)) := by
    ext v
    obtain ⟨v', hv, hev⟩ := freeSpace_realize v.property
    rw [← show trialStrongPoint hv = v from Subtype.ext hev, ← he, coordinateGradient_at G,
      trialWeakPhasePair_physical]
    exact G.slope_eq hyB hv
  have hE : HasFDerivAt ((einsteinStationary c).e ∘ freeSpace.subtypeL)
      (trialWeakPhasePair (coordinateGradient G (Q z))) (Q z) := by
    rw [← hgrad]
    apply HasFDerivAt.comp _ _ freeSpace.subtypeL.hasFDerivAt
    change HasFDerivAt (einsteinStationary c).e (fderiv ℝ (einsteinStationary c).e (Q z)) (Q z : Phase)
    rw [← hey]
    exact (G.energy_analytic hyB).differentiableAt.hasFDerivAt
  have hd := (hE.comp z (inverseShear_hasFDerivAt c z)).sub (strongFree_hasFDerivAt z)
  have hD : HasFDerivAt (trialEinsteinPhysicalRemainder c)
      ((trialWeakPhasePair (coordinateGradient G (Q z))).comp
        (.id ℝ E - (shear c z + (shear c).flip z)) - trialWeakPhasePair z) z := by
    rw [physicalRemainder_eq c]
    exact hd
  rw [hD.fderiv]
  ext v
  change trialWeakPhasePair (coordinateGradient G (Q z)) (v - (shear c z v + shear c v z)) -
    trialWeakPhasePair z v = trialWeakPhasePair (correctedGradient G z) v
  rw [map_sub, ← shearAdjoint_pair]
  simp only [correctedGradient, Q, map_sub, sub_apply]

/-- The stationary energy and the literal uncut inverse shear supply the
physical analytic gradient, including its normalization at the vacuum. -/
def trialEinsteinPhysicalGradient (c : Constants) : TrialEinsteinPhysicalGradient c :=
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  ⟨correctedGradient G, correctedGradient_analytic G, correctedGradient_agrees G,
    correctedGradient_vacuum G, correctedGradient_linearization G⟩

theorem trialEinsteinTaylorCutoff_physicalBounds (c : Constants) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (N : ℕ) {y : Amp} (hy : X 2 y), xNorm 2 y ≤ r →
      (∃ g : Amp, X 2 g ∧ xNorm 2 g ≤ C * xNorm 2 y ^ 2 ∧ ∀ v : Amp, ∀ hv : X 2 v,
        fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2))
          (trialStrongPoint hy) (trialStrongPoint hv) = 2 * (pairAmp g v).re) ∧
      (∀ v w : Amp, ∀ (hv : X 2 v) (hw : X 2 w),
        |fderiv ℝ (fderiv ℝ (trialTaylorCutoff (trialEinsteinPhysicalRemainder c) (N + 2)))
          (trialStrongPoint hy) (trialStrongPoint hv) (trialStrongPoint hw)| ≤
          C * xNorm 2 y * normAmp v * normAmp w) :=
  trialEinsteinTaylorCutoff_gradient_hessian_bound (trialEinsteinPhysicalGradient c)


end QG.Scalar.Scattering
