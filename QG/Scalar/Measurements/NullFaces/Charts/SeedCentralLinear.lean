import QG.Scalar.Measurements.NullFaces.Charts.SeedPolarJointScalar
import QG.Scalar.Measurements.NullFaces.Charts.FlatDiamondGreen
import QG.Scalar.Measurements.Area.Multipoles.FlatWaveKirchhoff
import QG.Scalar.Measurements.Area.Multipoles.FlatMarkFlight

/-! Exact vacuum-strength derivative of the original seed on the central world line. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff Topology

namespace QG.Scalar.Laboratory

open QG.Canonical QG.Scalar.Geometry QG.Scalar.Geometry.AuxiliaryPrice
open QG.Canonical.BH.FractionSymbol
open PilotGrazingAmbient PilotGrazingNewtonMargin
open private flatGreen_regular from QG.Scalar.Measurements.NullFaces.Charts.FlatDiamondGreen
open private singletonLapse from QG.Scalar.Measurements.NullFaces.Charts.FacePastSphericalTube
open private rimSignedSeedLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotRimConeJointGerm
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private carrierRadialDirection measurable_carrierRadialDirection
  from QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierKirchhoff

set_option autoImplicit false

private theorem kirchhoff_sphere_unit :
    ∀ᵐ n ∂carrierKirchhoffSphere, ‖n‖ = 1 := by
  unfold carrierKirchhoffSphere
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff measurable_carrierRadialDirection.aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)]
  filter_upwards [(Measure.ae_ne (volume : Measure Space3) (0 : Space3)).filter_mono
    (ae_mono (Measure.restrict_le_self (s := Metric.ball (0 : Space3) 1)))] with n hn
  rw [carrierRadialDirection, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

private theorem signedSeed_smul (χ : Test) (shape η : ℝ) :
    rimSignedSeedLabel χ (η,shape) = η • rimSignedSeedLabel χ (1,shape) := by
  simp only [rimSignedSeedLabel, smul_add, smul_smul, one_smul, mul_one]
  rw [mul_comm η (-shape)]

private theorem signedSeed_unitMomentum (χ : Test) (shape : ℝ) (r : Space3) :
    (rimSignedSeedLabel χ (1,shape)).2.2 r = (1 - shape * ‖r‖ ^ 2) * χ r := by
  have h : radialSquared χ r = ‖r‖ ^ 2 * χ r := by
    unfold radialSquared
    rw [SchwartzMap.smulLeftCLM_apply (by fun_prop)]
    rfl
  simp only [rimSignedSeedLabel, mul_one, one_smul, momentumPulse,
    Prod.smul_mk, Prod.mk_add_mk, add_apply, smul_apply, smul_eq_mul, h]
  ring

private theorem freeSeed_centre_polynomial {c : Constants} {χ : Test} (hχ : Completion χ)
    (shape : ℝ) :
    (fun t : ℝ => position (freeFlight t (energyData c (rimSignedSeedLabel χ (1,shape)))) sc 0)
      =ᶠ[𝓝 0] (fun t => t * (1 - shape * t ^ 2)) := by
  let z := rimSignedSeedLabel χ (1,shape)
  obtain ⟨ε,hε,hχeq⟩ := Metric.eventually_nhds_iff.mp hχ.2
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  have ht' : |t| < ε := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  change position (freeFlight t (energyData c z)) sc 0 = _
  rw [flat_freeFlight_position_kirchhoff (CarrierLabels.smoothLabels c z) sc t 0]
  obtain ⟨hq,hv⟩ := CarrierLabels.readLabel c z sc
  rw [hq,hv]
  have hq0 : QG.Boson.Labels.sliceComponent sc z.1 = 0 := by
    simp [z, rimSignedSeedLabel, momentumPulse, QG.Boson.Labels.sliceComponent, sc]
  rw [hq0]
  have hMean :
      (fun n : Space3 => (QG.Boson.Labels.sliceComponent sc z.2) (0 + t • n))
        =ᵐ[carrierKirchhoffSphere] (fun _ => 1 - shape * t ^ 2) := by
    filter_upwards [kirchhoff_sphere_unit] with n hn
    have hn : ‖t • n‖ = |t| := by rw [norm_smul, Real.norm_eq_abs, hn, mul_one]
    have hOne : χ (t • n) = 1 := hχeq (by simpa only [Metric.mem_ball, dist_zero_right, hn] using ht')
    change z.2.2 (0 + t • n) = _
    rw [zero_add, signedSeed_unitMomentum, hOne, mul_one, hn, sq_abs]
  let _ : IsProbabilityMeasure carrierKirchhoffSphere := carrierKirchhoffSphere_probability
  rw [integral_congr_ae hMean]
  simp

variable {c : Constants} {x : Realized c}

/-- The original signed seed has the exact first-strength central scalar
derivative on a neighbourhood of the equator, in the ADM date. -/
theorem seedIncoming_centralStrengthDerivative (e : QG.Canonical.Background x)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt
      (fun η => seedIncoming_signedScalar e χ ((η,shape),t,0))
      (t * (1 - shape * t ^ 2)) 0 := by
  filter_upwards [freeSeed_centre_polynomial (c := c) hχ shape] with t ht
  rw [← ht]
  have h := flatMark_scalarFlight e (rimSignedSeedLabel χ (1,shape)) (t,0)
  apply h.congr_of_eventuallyEq
  refine .of_forall fun η => ?_
  simp only [seedIncoming_signedScalar, Canonical.waitScalar, Canonical.segment,
    Canonical.restart, List.take_zero, Canonical.follow, List.foldl_nil, List.getElem?_cons_zero,
    Option.getD_some, zero_add, radialPoint, zero_smul]
  rw [signedSeed_smul χ shape η]


def centralDateDerivative (F : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun t => F (q.1,t)) q.2

private theorem centralDateDerivative_eq {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) :
    centralDateDerivative F q = fderiv ℝ F q (0,1) :=
  (hF.hasFDerivAt.comp_hasDerivAt q.2
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id' q.2))).deriv

private theorem centralDateDerivative_smooth {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : ContDiffAt ℝ ∞ F q) :
    ContDiffAt ℝ ∞ (centralDateDerivative F) q := by
  apply ((hF.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0,1) : ℝ × ℝ)))).congr_of_eventuallyEq
  exact ((hF.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).mono fun p hp =>
    centralDateDerivative_eq (hp.differentiableAt (by simp))

private theorem centralDateDerivative_parameter {F : ℝ × ℝ → ℝ} {V : ℝ → ℝ}
    {t : ℝ} (hF : ContDiffAt ℝ 2 F (0,t))
    (hV : ∀ᶠ s in 𝓝 t, HasDerivAt (fun η => F (η,s)) (V s) 0) :
    HasDerivAt (fun η => centralDateDerivative F (η,t)) (deriv V t) 0 := by
  let G : ℝ × Four → ℝ := fun q => F (q.1,q.2.1)
  let U : Function4 := V ∘ Prod.fst
  have hG (p : Four) (hp : ContDiffAt ℝ 2 F (0,p.1)) : ContDiffAt ℝ 2 G (0,p) :=
    hp.comp (0,p) (contDiffAt_fst.prodMk contDiffAt_snd.fst)
  have hNear : ∀ᶠ p : Four in 𝓝 (t,0), HasDerivAt (fun η => G (η,p)) (U p) 0 :=
    (continuous_fst.continuousAt (x := ((t,0) : Four))).eventually hV
  have hWave := QG.Scalar.Fields.hasDerivAt_d4_of_family (hG (t,0) hF) hNear 0
  have hU : DifferentiableAt ℝ U (t,0) := by
    have hP := (hF.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((1,0) : ℝ × ℝ)))
    have hLine : ContDiffAt ℝ 1 (fun q : Four => ((0 : ℝ),q.1)) (t,0) :=
      contDiffAt_const.prodMk contDiffAt_fst
    have hU' := (hP.comp (t,0) hLine).differentiableAt one_ne_zero
    apply hU'.congr_of_eventuallyEq
    have hS : Tendsto (fun p : Four => ((0 : ℝ),p.1)) (𝓝 (t,0)) (𝓝 (0,t)) :=
      (continuous_const.prodMk continuous_fst).continuousAt
    filter_upwards [hNear,hS.eventually (hF.eventually (by simp))] with p hp hfp
    exact hp.unique ((hfp.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 p.1)))
  rw [QG.Scalar.Geometry.ADM.d4_time hU] at hWave
  apply hWave.congr_of_eventuallyEq
  have hS : Tendsto (fun η : ℝ => (η,t)) (𝓝 0) (𝓝 (0,t)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [hS.eventually (hF.eventually (by simp))] with η hη
  have hLine : ContDiffAt ℝ 2 (fun q : Four => (η,q.1)) (t,0) :=
    contDiffAt_const.prodMk contDiffAt_fst
  exact (QG.Scalar.Geometry.ADM.d4_time ((hη.comp (t,0) hLine).differentiableAt (by simp))).symm


/-- The iterated past-directed unit proper-time rate, evaluated with the
same central lapse at each differentiation. -/
def centralProperJet (v F : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => F
  | n+1 => fun q => v q * centralDateDerivative (centralProperJet v F n) q

private theorem centralProperJet_smooth {v F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hv : ContDiffAt ℝ ∞ v q) (hF : ContDiffAt ℝ ∞ F q) (n : ℕ) :
    ContDiffAt ℝ ∞ (centralProperJet v F n) q := by
  induction n with
  | zero => exact hF
  | succ n ih => exact hv.mul (centralDateDerivative_smooth ih)

private theorem centralProperJet_vacuum {v F : ℝ × ℝ → ℝ}
    (hF : (fun t => F (0,t)) =ᶠ[𝓝 0] (fun _ => 0)) (n : ℕ) :
    (fun t => centralProperJet v F n (0,t)) =ᶠ[𝓝 0] (fun _ => 0) := by
  induction n with
  | zero => exact hF
  | succ n ih =>
    filter_upwards [ih.deriv] with t ht
    change v (0,t) * deriv (fun s => centralProperJet v F n (0,s)) t = 0
    rw [ht, deriv_const, mul_zero]

private theorem centralProperJet_strength_step {v F : ℝ × ℝ → ℝ} {P Q : ℝ → ℝ}
    (hv : ContDiffAt ℝ ∞ v (0,0)) (hF : ContDiffAt ℝ ∞ F (0,0))
    (hVac : (fun t => F (0,t)) =ᶠ[𝓝 0] fun _ => 0)
    (hV : (fun t => v (0,t)) =ᶠ[𝓝 0] fun _ => -1)
    (hP : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun η => F (η,t)) (P t) 0)
    (hQ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt P (-Q t) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun η => v (η,t) * centralDateDerivative F (η,t)) (Q t) 0 := by
  have hC : Tendsto (fun t : ℝ => ((0 : ℝ),t)) (𝓝 0) (𝓝 (0,0)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hPnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ s in 𝓝 t, HasDerivAt (fun η => F (η,s)) (P s) 0 := by
    obtain ⟨U,hUP,hU,hU₀⟩ := eventually_nhds_iff.mp hP
    have hN : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ U := hU.mem_nhds hU₀
    exact hN.mono fun t ht => (show ∀ᶠ s in 𝓝 t, s ∈ U from hU.mem_nhds ht).mono hUP
  filter_upwards [hC.eventually ((hv.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
    hC.eventually ((hF.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)),
    hV, hVac.deriv, hPnear, hQ] with t hvt hFt hv0 hVac' hPt hQt
  have h₁ := (hvt.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const 0 t))
  have h₂ := centralDateDerivative_parameter hFt hPt
  have h := h₁.fun_mul h₂
  change HasDerivAt _ (_ * deriv (fun s => F (0,s)) t + v (0,t) * deriv P t) 0 at h
  simpa only [Function.comp_apply,hv0,hVac', deriv_const, mul_zero, zero_add, hQt.deriv, neg_mul, one_mul, neg_neg] using h

private theorem centralSeed_limit_from_derivative {J : ℝ → ℝ} {k : ℝ}
    (h : HasDerivAt J k 0) (h₀ : J 0 = 0) :
    Tendsto (fun η => J η / η) (𝓝[≠] (0 : ℝ)) (𝓝 k) := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at h
  simpa only [h₀, zero_add, sub_zero, smul_eq_mul, div_eq_inv_mul] using h

/-- The three proper-time central jets have the linearized values
required by the low-mode estimate. Both strength signs use the
same nonlinear central field, lapse and vacuum. -/
theorem seedIncoming_centralProperJet_limits (e : QG.Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) :
    let F (q : ℝ × ℝ) := seedIncoming_signedScalar e χ ((q.1,shape),q.2,0)
    let v (q : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((q.1,shape),q.2,0))⁻¹
    let J (n : ℕ) (η : ℝ) := centralProperJet v F n (η,0) / η
    Tendsto (J 1) (𝓝[≠] (0 : ℝ)) (𝓝 (-1)) ∧
      Tendsto (J 2) (𝓝[≠] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (J 3) (𝓝[≠] (0 : ℝ)) (𝓝 (6 * shape)) := by
  dsimp only
  let q (a : ℝ × ℝ) : Param × ℝ × ℝ := ((a.1,shape),a.2,0)
  let F := seedIncoming_signedScalar e χ ∘ q
  let v (a : ℝ × ℝ) := -(seedIncoming_signedLapse e χ (q a))⁻¹
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  obtain ⟨U,hU,hU₀,hΦ⟩ := seedIncoming_signedScalar_near e G hFlow χ shape
  have hPhi : ContDiffAt ℝ ∞ (seedIncoming_signedScalar e χ) (q (0,0)) :=
    hΦ.contDiffAt (hU.mem_nhds hU₀)
  have hF : ContDiffAt ℝ ∞ F (0,0) := hPhi.comp (0,0) hq.contDiffAt
  obtain ⟨O,hO,hO₀,_,hN,_,_,hNpos,_⟩ :=
    seedIncoming_registeredProfiles e G hFlow hLift χ shape
  have hLapse : ContDiffAt ℝ ∞ (seedIncoming_signedLapse e χ) (q (0,0)) :=
    hN.contDiffAt (hO.mem_nhds hO₀)
  have hv : ContDiffAt ℝ ∞ v (0,0) :=
    (((hLapse.comp (0,0) hq.contDiffAt).inv (hNpos _ hO₀).ne').neg)
  have hFvac : (fun t : ℝ => F (0,t)) =ᶠ[𝓝 0] fun _ => 0 := by
    refine .of_forall fun t => ?_
    simp only [F, Function.comp_apply, q, seedIncoming_signedScalar, rimSignedSeedLabel,
      mul_zero, zero_smul, zero_add]
    rw [(seedVacuum_waitFields (e := e)).2]
    rfl
  have hvac : (fun t : ℝ => v (0,t)) =ᶠ[𝓝 0] fun _ => -1 := by
    refine .of_forall fun t => ?_
    have h := (seedVacuum_axis (flatGreen_regular (e := e) t) 0).2.1
    change -(seedIncoming_signedLapse e χ ((0,shape),t,0))⁻¹ = -1
    have he : seedIncoming_signedLapse e χ ((0,shape),t,0) = 1 := by
      simpa only [seedIncoming_signedLapse, seedIncoming_signedAux, rimSignedSeedLabel,
        mul_zero, zero_smul, zero_add, singletonLapse] using h
    rw [he, inv_one]
  let P (t : ℝ) := t * (1 - shape * t ^ 2)
  let P₁ (t : ℝ) := -1 + 3 * shape * t ^ 2
  let P₂ (t : ℝ) := -6 * shape * t
  let P₃ (_ : ℝ) := 6 * shape
  have hP : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun η => F (η,t)) (P t) 0 :=
    seedIncoming_centralStrengthDerivative e hχ shape
  have hP₁ (t : ℝ) : HasDerivAt P (-P₁ t) t := by
    convert (hasDerivAt_id' t).mul ((((hasDerivAt_id' t).pow 2).const_mul shape).const_sub 1) using 1
    simp only [P₁, Pi.pow_apply]
    ring
  have hP₂ (t : ℝ) : HasDerivAt P₁ (-P₂ t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul (3 * shape)).const_add (-1) using 1
    unfold P₂
    ring
  have hP₃ (t : ℝ) : HasDerivAt P₂ (-P₃ t) t := by
    convert (hasDerivAt_id' t).const_mul (-6 * shape) using 1
    unfold P₃
    ring
  have h₁ := centralProperJet_strength_step hv hF hFvac hvac hP (.of_forall hP₁)
  have h₂ := centralProperJet_strength_step hv (centralProperJet_smooth hv hF 1)
    (centralProperJet_vacuum (v := v) hFvac 1) hvac h₁ (.of_forall hP₂)
  have h₃ := centralProperJet_strength_step hv (centralProperJet_smooth hv hF 2)
    (centralProperJet_vacuum (v := v) hFvac 2) hvac h₂ (.of_forall hP₃)
  have conclude (i : ℕ) (k : ℝ) (hi : HasDerivAt (fun η => centralProperJet v F i (η,0)) k 0) :=
    centralSeed_limit_from_derivative hi (centralProperJet_vacuum (v := v) hFvac i).eq_of_nhds
  exact ⟨conclude 1 (-1) (by simpa [P₁, centralProperJet] using h₁.self_of_nhds),
    conclude 2 0 (by simpa [P₂, centralProperJet] using h₂.self_of_nhds), conclude 3 _ (by simpa only [centralProperJet] using h₃.self_of_nhds)⟩


/-- Pulling the central scalar back by a proper-time solution gives the
same iterated rate. The equation for the clock is used throughout
the neighbourhood where the derivatives are taken. -/
theorem centralProperJet_eq_clock {F v : ℝ × ℝ → ℝ} {η u : ℝ} {T : ℝ → ℝ}
    (hF : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ ∞ F (η,T s))
    (hv : ∀ᶠ s in 𝓝 u, ContDiffAt ℝ ∞ v (η,T s))
    (hT : ∀ᶠ s in 𝓝 u, HasDerivAt T (v (η,T s)) s) (n : ℕ) :
    iteratedDeriv n (fun s => F (η,T s)) =ᶠ[𝓝 u] (fun s => centralProperJet v F n (η,T s)) := by
  induction n with
  | zero => simp [centralProperJet]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv, hF, hv, hT] with s hs hFs hvs hTs
    rw [hs]
    let J := centralProperJet v F n
    have hJ : DifferentiableAt ℝ (fun t => J (η,t)) (T s) :=
      ((centralProperJet_smooth hvs hFs n).comp (T s)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    change deriv ((fun t => J (η,t)) ∘ T) s = v (η,T s) * deriv (fun t => J (η,t)) (T s)
    rw [(hJ.hasDerivAt.comp s hTs).deriv, mul_comm]

/-- The normalized polynomial in the three proper-time jets at the
initial central event tends to the strict dipole coefficient. -/
theorem seedIncoming_centralDipoleCoefficient_limit (e : QG.Canonical.Background x)
    (G : EinsteinFlow c) (hFlow : e.flow = G.flow) (hLift : e.lift = G.base.lift)
    {χ : Test} (hχ : Completion χ) (shape : ℝ) :
    let F (q : ℝ × ℝ) := seedIncoming_signedScalar e χ ((q.1,shape),q.2,0)
    let v (q : ℝ × ℝ) := -(seedIncoming_signedLapse e χ ((q.1,shape),q.2,0))⁻¹
    let J (n : ℕ) (η : ℝ) := centralProperJet v F n (η,0) / η
    Tendsto (fun η => -J 1 η * J 3 η / 15 + c.gamma * η^2 * (J 1 η)^4 / 30 +
      4 * (J 2 η)^2 / 45) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * shape / 5)) := by
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := seedIncoming_centralProperJet_limits e G hFlow hLift hχ shape
  have hη : Tendsto (fun η : ℝ => η) (𝓝[≠] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((h₁.neg.mul h₃).div tendsto_const_nhds (by norm_num : (15 : ℝ) ≠ 0)).add
      (((tendsto_const_nhds (x := c.gamma)).mul (hη.pow 2)).mul (h₁.pow 4)
        |>.div tendsto_const_nhds (by norm_num : (30 : ℝ) ≠ 0))
      |>.add (((tendsto_const_nhds (x := (4 : ℝ))).mul (h₂.pow 2)).div
        tendsto_const_nhds (by norm_num : (45 : ℝ) ≠ 0))
  convert h using 2
  ring

end QG.Scalar.Laboratory
