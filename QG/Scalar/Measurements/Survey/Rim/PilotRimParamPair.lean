import QG.Scalar.Measurements.Survey.Rim.PilotRimParamRaw
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibrationGraph
import QG.Scalar.Measurements.Survey.Rim.PilotRimSiteDates
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibrationReturn
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

/-! The divided Hessian of the two original rim phases. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Canonical.StationSources QG.Scalar.Geometry
open QG.Scalar.Barriers (modes)
open QG.Scalar.Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.Scalar.Laboratory.PilotGrazingPhaseHessian (PhaseDiff)
open QG.ScalarModel.Stations (Record gridScale frequency)
open scoped Classical InnerProductSpace Topology
open private rimGrid_axis_label from QG.Scalar.Measurements.Survey.Rim.PilotRimGridImpulse
open private chosenRim_absIntegral from QG.Scalar.Measurements.Survey.Rim.PilotChosenRim

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 2500000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

private theorem rimParam_prod {u v : Param → ℝ} {O : Set Param}
    (hO : IsOpen O) {β : Param} (hβ : β ∈ O) {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ p ∈ O, DifferentiableAt ℝ u p ∧ DifferentiableAt ℝ (fderiv ℝ u) p ∧
      ‖fderiv ℝ (fderiv ℝ u) p‖ ≤ M)
    (hv : ∀ p ∈ O, DifferentiableAt ℝ v p ∧ DifferentiableAt ℝ (fderiv ℝ v) p ∧
      ‖fderiv ℝ (fderiv ℝ v) p‖ ≤ M) :
    let φ := fun p => (u p,v p)
    DifferentiableAt ℝ φ β ∧ DifferentiableAt ℝ (fderiv ℝ φ) β ∧
      ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ M := by
  intro φ
  let E : PhaseDiff × PhaseDiff →L[ℝ] (Param →L[ℝ] Param) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  have hE (s t : PhaseDiff) : E (s,t) = s.prod t := rfl
  have hFirst : (fun p => E (fderiv ℝ u p,fderiv ℝ v p)) =ᶠ[𝓝 β] fderiv ℝ φ := by
    filter_upwards [hO.mem_nhds hβ] with p hp
    change E (fderiv ℝ u p,fderiv ℝ v p) = fderiv ℝ φ p
    rw [hE, show φ = (fun p => (u p,v p)) from rfl, (hu p hp).1.fderiv_prodMk (hv p hp).1]
  let D₀ := fderiv ℝ (fderiv ℝ u) β
  let D₁ := fderiv ℝ (fderiv ℝ v) β
  have hD : HasFDerivAt (fderiv ℝ φ) (E.comp (D₀.prod D₁)) β :=
    (E.hasFDerivAt.comp β ((hu β hβ).2.1.hasFDerivAt.prodMk
      (hv β hβ).2.1.hasFDerivAt)).congr_of_eventuallyEq hFirst.symm
  refine ⟨(hu β hβ).1.prodMk (hv β hβ).1,hD.differentiableAt,?_⟩
  rw [hD.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro q
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,hE,ContinuousLinearMap.opNorm_prod]
  exact max_le
    ((D₀.le_opNorm q).trans (mul_le_mul_of_nonneg_right (hu β hβ).2.2 (norm_nonneg _)))
    ((D₁.le_opNorm q).trans (mul_le_mul_of_nonneg_right (hv β hβ).2.2 (norm_nonneg _)))

theorem pilotRimParam_pair (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim := pilotGrazingAnnulusCutoff J.lo J.posRadius
    ∃ O : Set Param, IsOpen O ∧ (↑P.box : Set Param) ⊆ O ∧
    ∃ M ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ C : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design.rimX = D.rimX →
    T.h₀ = pilotChosenPulse → 0 < T.ready → ∀ r : Record,
    (∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
      (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    let R := rimPhasePair S T r
    ∀ β ∈ O, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
      ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M := by
  obtain ⟨δ,hδ,raw⟩ := pilotRimParam_raw hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  obtain ⟨G,hG,hGraph⟩ := pilotRimGridCalibration_graph c χrim (hi := b) J.posRadius hρ κ hκ
  obtain ⟨O,hO,hCover,U,hU,hRaw⟩ := raw B hSize V hI hG
  obtain ⟨d,hd,hDen⟩ := exists_pilotChosenPulse_rimDenominator (w := w) (P := P) D
  let m := ∫ t, |pilotChosenPulse t|
  let stopFactor (i : Fin 6) := pilotChosenRimStartFactor D κ i + D.rimX (decide (i ≠ 0))
  let bound (i : Fin 6) := U * (|stopFactor i| + (stopFactor i)^2) * m^2 / d
  let M := max 1 (∑ i, bound i)
  have hU₀ := zero_le_one.trans hU
  have hBound (i : Fin 6) : bound i ≤ M :=
    (Finset.single_le_sum (f := bound) (fun j _ => by dsimp [bound]; positivity)
      (Finset.mem_univ i)).trans (le_max_right _ _)
  refine ⟨O,hO,hCover,M,le_max_left _ _,?_⟩
  filter_upwards [hGraph,eventually_pilotRim_stop_le D κ hκ zero_le_one (half_pos hτ)] with N hNGraph hDates
  intro L t₀ C A T hDesign hPulse _ r hSite R β hβ
  obtain ⟨hN,hDates⟩ := hDates
  have hGrid : 0 < gridScale N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hGrid₁ : gridScale N ≤ 1 := by
    unfold gridScale
    have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
    exact Real.rpow_le_one_of_one_le_of_nonpos hN₁ (by norm_num)
  have rows (i : Fin 6) (hi : i.val < 2) :
      let φ := fun β => Canonical.Stations.phase S P (T.arms i r) β / rimDenominator T i (T.arms i r)
      ∀ β ∈ O, DifferentiableAt ℝ φ β ∧ DifferentiableAt ℝ (fderiv ℝ φ) β ∧
        ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ M := by
    obtain ⟨hCarrier,hStartDate,hStopDate,y,p,hy,hb,hp,hTan,hr,hAnn,hLiteral⟩ := hSite i hi
    let a := T.arms i r
    let K := T.K i
    let radius := D.depth/(8*(N:ℝ))
    let f := pilotRimNormalize (pilotRimTensor χrim y p hr K hAnn)
    have hRadius : ρ/(N:ℝ) = radius := by dsimp only [ρ,radius]; rw [div_div]
    have hGraph := hNGraph i hi
    simp only [← hCarrier,hRadius] at hGraph
    obtain ⟨hK,_,_,hAmp,hMom⟩ := hGraph y p hy hb hp hTan hr hAnn
    have hK₀ := zero_lt_one.trans_le hK
    obtain ⟨z,hz⟩ := rimGrid_axis_label c i K f
    have hWindow := (T.limits.2.2 i r).2.2
    unfold Window at hWindow
    rw [hLiteral] at hWindow
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hAxis,_⟩ := hWindow
    have hAxis' (t : ℝ) : a.axis t = amplitude c.hbar z :=
      (show a.axis t = pilotChosenRimAxis c i K f from hAxis t).trans hz
    rw [hz] at hAmp hMom
    have hMom₀ : normAmp (energyData c z) ≤ G * Real.sqrt K := by
      simpa only [energyData,pow_zero,mul_one,xNorm_zero_eq_normAmp] using hMom 0 (by decide)
    have hMom₁ : xNorm 1 (energyData c z) ≤ G * (K * Real.sqrt K) := by
      simpa only [energyData,pow_one,mul_assoc] using hMom 1 (by decide)
    have hStart : 0 ≤ a.start := by rw [hStartDate]; exact (A.ready_pos.trans (A.ready_lt_start i)).le
    have hStop : a.stop ≤ P.time := by
      rw [hStopDate]
      have ht := hDates A i hi
      rw [one_mul] at ht
      change A.stop i ≤ τ/2
      have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
      exact ht.trans ((div_le_self (half_pos hτ).le hN₁))
    have hStopEq : a.stop = stopFactor i * gridScale N / K := by
      rw [show a.stop = A.stop i from hStopDate, A.rimStop i hi, A.rimStart i hi]
      simp only [stopFactor,pilotChosenRimDuration,pilotChosenShortUnit,← hCarrier,K]
      ring
    have hShort : K*a.stop = stopFactor i * gridScale N := by
      rw [hStopEq, mul_comm K, div_mul_cancel₀ _ hK₀.ne']
    have hMass : (∫ t, ‖a.h t‖) = m := by
      simp only [Real.norm_eq_abs,m]
      have hProfile := (installed_rim_profile (T := T) i hi r).1
      rw [hPulse] at hProfile
      change (∫ t, |(T.arms i r).h t|) = _
      rw [hProfile]
      exact chosenRim_absIntegral _ _ (sub_pos.mpr a.forward)
    let den := rimDenominator T i a
    have hLower : d*gridScale N ≤ den := hDen T hPulse hDesign i hi r
    have hDen₀ := (mul_pos hd hGrid).trans_le hLower
    let g := Canonical.Stations.phase S P a
    intro φ p hp
    obtain ⟨hD,hD',hEstimate⟩ := hRaw a z hK₀.le hAxis' hStart hStop hAmp hMom₀ hMom₁ p hp
    have hEq : φ = den⁻¹ • g := by
      funext p
      change g p / den = den⁻¹ * g p
      rw [div_eq_mul_inv,mul_comm]
    rw [hEq,fderiv_const_smul_field]
    refine ⟨hD.const_smul _,hD'.const_smul _,?_⟩
    rw [fderiv_const_smul hD']
    have hShort₂ : (stopFactor i * gridScale N)^2 ≤ (stopFactor i)^2 * gridScale N := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right hGrid₁ hGrid.le)
        (sq_nonneg _)
    have hCost : ‖fderiv ℝ (fderiv ℝ g) p‖ ≤
        (U * (|stopFactor i| + (stopFactor i)^2) * m^2) * gridScale N := by
      rw [hMass,hShort] at hEstimate
      refine hEstimate.trans ?_
      calc
        _ ≤ U * (|stopFactor i| * gridScale N + (stopFactor i)^2 * gridScale N) * m^2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hGrid.le) hShort₂) hU₀) (sq_nonneg _)
        _ = _ := by ring
    calc
      _ ≤ ‖den⁻¹‖ * ‖fderiv ℝ (fderiv ℝ g) p‖ := ContinuousLinearMap.opNorm_smul_le _ _
      _ = ‖fderiv ℝ (fderiv ℝ g) p‖ / den := by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr hDen₀.le), ← div_eq_inv_mul]
      _ ≤ ((U * (|stopFactor i| + (stopFactor i)^2) * m^2) * gridScale N) / (d * gridScale N) :=
        (div_le_div_of_nonneg_right hCost hDen₀.le).trans
          (div_le_div_of_nonneg_left (by positivity) (mul_pos hd hGrid) hLower)
      _ = bound i := by dsimp only [bound]; field_simp [hGrid.ne']
      _ ≤ M := hBound i
  exact rimParam_prod hO hβ (zero_le_one.trans (le_max_left ..))
    (rows 0 (by decide)) (rows 1 (by decide))

end QG.Scalar.Measurements.Stations
