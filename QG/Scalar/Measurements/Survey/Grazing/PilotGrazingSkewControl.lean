import QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolRow
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingChart

/-! Uniform value and derivative bounds on the powered date pairs of the actual seed skew. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.BH.RegularFlow
open QG.Canonical.Stations QG.Canonical.StationSources
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions
open QG.Scalar.Laboratory.PilotGrazingAmbient QG.Scalar.Laboratory.PilotGrazingDatePairs
open QG.Scalar.Laboratory.PilotGrazingSecantExtension QG.Scalar.Laboratory.PilotGrazingPhaseHessian
open Filter MeasureTheory Set
open QG.ScalarModel.Stations (Record)
open private grazingSynthesisLabel grazingLabel_eq_sum from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private energyData_add energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private candidateLine_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open scoped Classical Topology ContDiff

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1800000

private def labelLp (a : Label → Amp) (ha : ∀ z, Amplitude (a z))
    (hAdd : ∀ z v, a (z + v) = a z + a v) (hSmul : ∀ (k : ℝ) z, a (k • z) = k • a z) :
    Label →ₗ[ℝ] RealFrameAmbient where
  toFun z := ampLp (a z)
  map_add' z v := by rw [hAdd, ampLp_add (ha z) (ha v)]
  map_smul' k z := by
    change ampLp (a (k • z)) = k • ampLp (a z)
    have hs : k • a z = (k : ℂ) • a z := by rw [Complex.coe_smul]
    rw [hSmul, hs]
    exact ampLp_smul (k : ℂ) (ha z)

/-- On the span of fixed labels, ordinary amplitude is bounded by energy
amplitude. The comparison constant is local to this span. -/
private theorem labelSpan_norm_le (c : Constants) {U : Submodule ℝ Label}
    [FiniteDimensional ℝ U] :
    ∃ K ≥ (0:ℝ), ∀ z ∈ U, normAmp (amplitude c.hbar z) ≤ K * normAmp (energyData c z) := by
  let energy := (labelLp (energyData c) (energyData_amplitude c) (energyData_add c)
    (energyData_smul c)).comp U.subtype
  let ordinary := (labelLp (amplitude c.hbar) (amplitude_valid c.quantum)
    (amplitude_add_label c.hbar) (amplitude_smul_label c.hbar)).comp U.subtype
  have kernel (z : U) (hz : energy z = 0) : ordinary z = 0 := by
    have hz₀ := ae_of_ampLp_eq (energyData_amplitude c z.val) zero_amplitude
      (hz.trans ampLp_zero.symm)
    have hOrdinary : amplitude c.hbar z.val =ᵐ[volume] 0 :=
      (energy_toAmp_ae c z.val).symm.trans (hz₀.mono fun k hk => by
        simp only [toAmp, weightedAmp, hk, Pi.zero_apply, smul_zero])
    exact (ampLp_congr (amplitude_valid c.quantum _) zero_amplitude hOrdinary).trans ampLp_zero
  obtain ⟨lift, hLift⟩ := energy.rangeRestrict.exists_rightInverse_of_surjective (by simp)
  let read : energy.range →L[ℝ] RealFrameAmbient :=
    LinearMap.toContinuousLinearMap (ordinary.comp lift)
  have apply_read (z : U) : read (energy.rangeRestrict z) = ordinary z := by
    change ordinary (lift (energy.rangeRestrict z)) = ordinary z
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply kernel
    rw [map_sub, sub_eq_zero]
    exact congrArg Subtype.val (LinearMap.congr_fun hLift (energy.rangeRestrict z))
  refine ⟨‖read‖, norm_nonneg read, fun z hz => ?_⟩
  have h := read.le_opNorm (energy.rangeRestrict ⟨z, hz⟩)
  rw [apply_read] at h
  change ‖ampLp (amplitude c.hbar z)‖ ≤ ‖read‖ * ‖ampLp (energyData c z)‖ at h
  simpa only [ampLp_norm (amplitude_valid c.quantum z), ampLp_norm (energyData_amplitude c z)] using h

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C}

private theorem grazingLabel_norm_le (E : BumpFrame w) (K : ℝ) :
    ∃ J ≥ (0:ℝ), ∀ v : Fin E.n → Bool → ℝ,
      let z := grazingSynthesisLabel E K v
      normAmp (amplitude c.hbar z) ≤ J * normAmp (energyData c z) := by
  let labels (j : Fin E.n × Bool) : Label :=
    if j.2 then (0, E.tensor j.1, 0) else ((E.tensor j.1, 0), 0)
  let U := Submodule.span ℝ (range labels)
  let : FiniteDimensional ℝ U := Module.Finite.span_of_finite ℝ (finite_range labels)
  obtain ⟨J, hJ, bound⟩ := labelSpan_norm_le c (U := U)
  refine ⟨J, hJ, fun v => bound _ ?_⟩
  rw [grazingLabel_eq_sum]
  apply Submodule.sum_mem
  intro j _
  have hq : (((E.tensor j, 0), 0) : Label) ∈ U := Submodule.subset_span ⟨(j, false), rfl⟩
  have hp : ((0, E.tensor j, 0) : Label) ∈ U := Submodule.subset_span ⟨(j, true), rfl⟩
  exact U.add_mem (U.smul_mem _ (U.smul_mem _ hq)) (U.smul_mem _ (U.smul_mem _ hp))

/-- The given energy bound pays for the skew and its first derivative on all
powered date pairs, without any further bound on the physical axis. -/
theorem pilotGrazingSkewControl (F : EinsteinFlow c) {d A δ D B M : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4*D < F.time/δ)
    (hTime : P.time < D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    {O : Set Param} (hO : IsOpen O) (hpos : ∀ β ∈ O, 0 < β.1)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (flight : ∀ p ∈ O, ∀ i ∈ Icc 0 P.time, ∀ j ∈ Icc 0 P.time, ∀ w, SmoothEnergy w →
      let z := energyData c (seedLabel c χ p)
      SmoothEnergy (energyFlight F z i j w) ∧ normAmp (energyFlight F z i j w) ≤ A * normAmp w)
    (rates : ∀ a : Param, ‖a‖ = 1 →
      let z := fun β => energyData c (seedLabel c χ β)
      ∃ Y : SolvedDirection F z O D a, ∀ p ∈ O, ∀ q ∈ Icc 0 P.time, ∀ w, SmoothEnergy w →
        let g := gradientRate F (F.flow (z p) q) (Y.value (p,q)) w
        SmoothEnergy g ∧ normAmp g ≤ B * normAmp w)
    (banks : ∀ side t, t ∈ bumpDates u (date side) →
      let z := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
      normAmp (energyData c z) ≤ M) :
    ∃ M₀ ≥ (0:ℝ), ∃ M₁ ≥ (0:ℝ), ∀ q z, z ∈ O → orderedWeight (T.arms i r).h q ≠ 0 →
      let Q := fun β => seedFlightSkew F i r site β q
      ‖Q z‖ ≤ M₀ ∧ ‖fderiv ℝ Q z‖ ≤ M₁ := by
  have hA := zero_le_one.trans W.bound
  have hℏ := inv_nonneg.mpr c.quantum.le
  have hFuture := P.future.1.le
  choose normFactor hFactor hComparison using fun side => grazingLabel_norm_le (E side) (T.K i)
  let Z := max (normFactor false) (normFactor true) * M
  have axisBound (side : Bool) (t : ℝ) (ht : t ∈ bumpDates u (date side)) :
      normAmp ((T.arms i r).axis t) ≤ Z := by
    rw [← (grazing_endpoint_label i r site side ht).1]
    refine (hComparison side _).trans ?_
    apply mul_le_mul (show normFactor side ≤ max (normFactor false) (normFactor true) by
      cases side
      · exact le_max_left _ _
      · exact le_max_right _ _) (banks side t ht) (Real.sqrt_nonneg _)
    exact (hFactor false).trans (le_max_left _ _)
  let M₁ := c.hbar⁻¹ * (B * A * M * (A * M)) * P.time
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  refine ⟨A * Z^2, by positivity, M₁, hM₁, ?_⟩

  have powered := (pilotGrazing_poweredDates site).2
  have hDates (side : Bool) : bumpDates u (date side) ⊆ Ioo (-D) D := by
    intro t ht
    obtain ⟨h₀, h₁⟩ := powered side ht
    exact ⟨(neg_lt_zero.mpr hD₀).trans h₀, h₁.trans hTime⟩
  intro q β hβ hpow Q
  let sides := grazing_powered_dates_of_weight i r site hpow
  let earlier := sides.2.2.choose
  let later := sides.2.1.choose
  have he : q.2 ∈ bumpDates u (date earlier) := sides.2.2.choose_spec
  have hl : q.1 ∈ bumpDates u (date later) := sides.2.1.choose_spec
  let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
  let base (p : Param) := energyData c (seedLabel c χ p)
  have hS := Ioo_subset_Icc_self (powered earlier he)
  have hT := Ioo_subset_Icc_self (powered later hl)
  have hsub : Icc q.2 q.1 ⊆ Icc 0 P.time := Icc_subset_Icc hS.1 hT.2
  have hs := abs_lt.mpr (hDates earlier he)
  have ht := abs_lt.mpr (hDates later hl)
  have hLen : q.1 - q.2 ≤ P.time := by linarith [hS.1, hT.2]
  have hRead : EqOn Q (fun p =>
      endpointRead c zₜ (coordinates 0 (energyFlight F (base p) q.2 q.1 (energyData c zₛ)))) O := by
    intro p _
    simp only [Q, seedFlightSkew, dite_eq_left hpow, seedFlightRead, zₛ, zₜ, base]
    rfl
  refine ⟨?_, ?_⟩
  · have hValue := seedFlightRead_norm_bound F W hδ hD i r site hβ hx he hl hs ht
      (axisBound earlier q.2 he) (axisBound later q.1 hl)
    simpa only [Q, seedFlightSkew, dite_eq_left hpow] using hValue
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm hM₁
    intro a ha
    obtain ⟨Y, hRates⟩ := rates a ha
    have heE := CarrierLabels.smoothLabels c zₛ
    have hlE := CarrierLabels.smoothLabels c zₜ
    have hFirst := registered_first_tested F W hδ hD hs ht hO hβ a zₜ hx heE cx
      (Yₐ := fun t => Y.value (β,t))
      (fun t hq => ⟨Y.smooth _ ⟨hβ,hq⟩, Y.derivative β hβ t hq⟩)
      (fun m => (Y.joint m).continuousOn.comp (f := fun t => (β,t))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hβ,hq⟩)) hRead
    have cs : ContDiffOn ℝ 1 Q O :=
      (seedFlightSkew_smooth_on F W hδ hD₀ hD i r site hDates hO hpos hx cx q).of_le (by simp)
    have hd := (cs.differentiableOn (by decide) β hβ).differentiableAt (hO.mem_nhds hβ)
    rw [(hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (candidateLine_hasDerivAt β a) (by simp)).unique hFirst]
    have hbnd := first_tested_integral_bound F sides.1.le (K := 1) zero_le_one hA hB
      (z := base β) (E₀ := M) (L₀ := M) (Yₐ := fun t => Y.value (β,t))
      (by simpa only [Real.sqrt_one, mul_one] using banks earlier q.2 he)
      (by simpa only [Real.sqrt_one, mul_one] using banks later q.1 hl)
      (fun t hq => by
        have he' := flight β hβ _ hS _ (hsub hq) _ heE
        have hl' := flight β hβ _ hT _ (hsub hq) _ hlE
        exact ⟨he'.1, hl'.1, he'.2, hl'.2⟩)
      (fun t hq =>
        hRates β hβ t (hsub hq) _ (flight β hβ _ hS _ (hsub hq) _ heE).1)
    simp only [mul_one] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_left hLen (by positivity))

end QG.Scalar.Measurements.Stations
