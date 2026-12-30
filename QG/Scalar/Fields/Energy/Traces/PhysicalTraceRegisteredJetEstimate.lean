import QG.Scalar.Fields.Energy.Traces.PhysicalTraceRegisteredJetTail

/-! The complementary-jet error on the common clock's literal physical stage. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
open QG.Scalar.Integration QG.Canonical.ClockMargins
open ScalarModel.BH (Schedule r active units activation)
open Dirichlet (x_sub xNorm_zero_eq_normAmp)
open private physicalTrace_highBand_toEnergy from QG.Scalar.Fields.Energy.Traces.PhysicalTraceMeshComplementFitted
open private active_ratio from QG.Scalar.Geometry.Radial.Mesh.RadialNativeQualification
open private tubeRatio_subpower_const tubeRatio_subpower_add tubeRatio_subpower_mul
  tubeRatio_subpower_pow from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatioGrowth
open private tubeRatio_subpower_of_paid_le from
  QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledTubeRatio

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {J : ℝ} {a : QG.Canonical.BH.Pair J} {s : Schedule}
variable {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}

/-- This is the literal difference of the local complementary jet integrand
and the uncompressed integrand, including the four exterior factors. -/
def physicalTraceRegisteredJetIntegrand {j : ℕ} (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (w : SignedFreeNativeEnergy (s.band j))
    (y : Space3) : ℝ :=
  let P := physicalTrace_installedMeshEnergy S hb y
  let H := physicalTrace_translateNativeEnergy (s.band j) y
  physicalTrace_installedExteriorWeight (nativeRadialScalarStage S) w y *
    (regularEnergyCorrectionLocalJet U P H w - U (H w))

/-- The complementary error integrated on physical Lebesgue space, as a
function of the entire screened label. -/
def physicalTraceRegisteredJetDifference {j : ℕ} (S : Stage s j) (hb : 2 ≤ s.band j)
    (U : SignedFreeNativeEnergy (s.band j) → ℝ) (x : screenSpace) : ℝ :=
  ∫ y, physicalTraceRegisteredJetIntegrand S hb U (signedFreeNativeHighEnergy (s.band j) x) y

private theorem registeredJet_price_mono {j : ℕ} (S : Stage s j) {L M C₁ C₂ : ℝ}
    (hL : 0 ≤ L) (hLM : L ≤ M) (h₁ : 0 ≤ C₁) (h₂ : 0 ≤ C₂) :
    physicalTrace_installedJetPrice S L C₁ C₂ ≤ physicalTrace_installedJetPrice S M C₁ C₂ := by
  dsimp only [physicalTrace_installedJetPrice]
  gcongr

/-- Apply the installed estimate on the original registered stage. The tail is
stated on a physical Fourier representative, independently of the chosen L²
representative of the label. -/
theorem physicalTrace_registered_jet_estimate_at (V : RegisteredFractionInstallation a s)
    {j : ℕ} (hb : 2 ≤ s.band j) (U : SignedFreeNativeEnergy (s.band j) → ℝ)
    (hU : ContDiff ℝ 2 U) (x : screenSpace) (u : Amp) (hu : frameRep x =ᵐ[volume] u)
    {ρ M C₁ C₂ ε : ℝ} (hρ : 0 < ρ) (hM : ‖signedFreeNativeHighEnergy (s.band j) x‖ + ρ ≤ M)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h₁ : ∀ w, ‖fderiv ℝ U w‖ ≤ C₁) (h₂ : ∀ w, ‖iteratedFDeriv ℝ 2 U w‖ ≤ C₂)
    (hOutside : ∀ w ∈ ball (signedFreeNativeHighEnergy (s.band j) x) ρ,
      ∀ y ∉ closedBall (0 : Space3) (s.band j), physicalTraceRegisteredJetIntegrand (V.stage j) hb U w y = 0)
    (hTail : ∀ y ∈ closedBall (0 : Space3) (s.band j),
      xNorm 0 (physicalTraceRegisteredComplement s j (DS.translate y u)) ≤ ε) :
    let E := physicalTraceRegisteredJetDifference (V.stage j) hb U
    DifferentiableAt ℝ E x ∧ ‖E x‖ + ‖fderiv ℝ E x‖ ≤
      physicalTrace_installedJetPrice (nativeRadialScalarStage (V.stage j)) M C₁ C₂ * ε := by
  intro E
  let z := signedFreeNativeHighEnergy (s.band j) x
  have hHigh := signedFreeNativeHighEnergy_read (s.band j) x
  have hRead : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) u := by
    refine hHigh.trans ?_
    filter_upwards [hu] with k hk
    by_cases h : ‖k‖ ≤ (s.band j)^2 <;> simp [registeredTrace_highBand, hk, h]
  have hTail' (y : Space3) (hy : y ∈ closedBall (0 : Space3) (s.band j)) :
      xNorm 0 (physicalTraceRegisteredComplement s j (DS.translate y (frameRep x))) ≤ ε := by
    change xNorm 0 (toEnergy units _) ≤ ε
    rw [← physicalTrace_installed_complement_norm (V.stage j) hb z (frameRep x) y hHigh,
      physicalTrace_installed_complement_norm (V.stage j) hb z u y hRead]
    exact hTail y hy
  obtain ⟨_, hDiff, hEst⟩ := physicalTrace_installed_jet_estimate (V.stage j) hb U hU x
    hρ hC₁ hC₂ h₁ h₂ hOutside hTail'
  have hε : 0 ≤ ε := (xNorm_nonneg _ _).trans (hTail 0 (mem_closedBall_self (by linarith)))
  exact ⟨hDiff, hEst.trans (mul_le_mul_of_nonneg_right
    (registeredJet_price_mono _ (by positivity) hM hC₁ hC₂) hε)⟩

/-- On every active dyad of the common clock, the paid order-zero reference
row and the fitted path comparison bound the original energy labels. -/
theorem physicalTrace_registered_jet_label_cap (D : RegisteredClockStarts a A extra)
    (N : ℕ) (P : FittedPath (D.schedule N) a) (i : Bool) :
    let s := D.schedule N
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j →
      ∀ (f : Bool) (x : screenSpace), frameRep x =ᵐ[volume]
        native R j (regularHeatScheduledPath (referencePath a) P.z f i R t) →
        ‖signedFreeNativeHighEnergy (s.band j) x‖ ≤
          2 * (r j ^ ScheduleInputs.exponent (s.m j) + 1) := by
  intro s
  have hRef := eventually_active_stage_of_eventually
    (p := fun j _ => ReferenceActivationCost a s 0 j (r j ^ ScheduleInputs.exponent (s.m j)))
    ((D.reference N 0).mono fun _ h _ _ => h)
  filter_upwards [hRef, P.follows i, P.accuracy i 0 1, eventually_ge_atTop (1 : ℝ)]
    with R hR hFollow hAccuracy hR₁ t ht j hj f x hx
  let u := regularHeatScheduledPath (referencePath a) P.z f i R t
  let v := referencePath a i t
  let M := r j ^ ScheduleInputs.exponent (s.m j)
  have hDate := ht.2.trans (activation_relative_le_fourth s hj)
  have hRefBound : xNorm 0 v ≤ M := (hR j hj i t ⟨ht.1, hDate⟩).2
  have hV : X 0 v := ((a.ref i).evolution.lift _).2.1 0
  have hNativeFit : X 0 u ∧ xNorm 0 u ≤ M + 1 := by
    cases f
    · exact ⟨hV, hRefBound.trans (le_add_of_nonneg_right zero_le_one)⟩
    · have hU : X 0 (P.z i R t) := (hFollow t ht).1 0
      have hF := (hAccuracy t ht).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hR₁))
      change xNorm 0 (P.z i R t - v) ≤ 1 at hF
      refine ⟨hU, ?_⟩
      change xNorm 0 (P.z i R t) ≤ M + 1
      calc
        _ ≤ xNorm 0 (P.z i R t - v) + xNorm 0 v := by
          simpa only [sub_add_cancel] using xNorm_add_le (x_sub hU hV) hV
        _ ≤ _ := by linarith
  obtain ⟨hNative, hNativeBound⟩ := regularEnergyGate_native_X₀_cap
    (zero_lt_one.trans_le hR₁) j (active_ratio R j hj).2 hNativeFit.1 hNativeFit.2
  let z := signedFreeNativeHighEnergy (s.band j) x
  have hHigh : signedFreeNativeEnergyRep z =ᵐ[volume] registeredTrace_highBand (s.band j) (native R j u) := by
    refine (signedFreeNativeHighEnergy_read _ x).trans ?_
    filter_upwards [hx] with k hk
    change frameRep x k = native R j u k at hk
    by_cases h : ‖k‖ ≤ (s.band j)^2 <;> simp [registeredTrace_highBand, hk, h]
  have hEnergy : toEnergy units (signedFreeNativeEnergyRep z) =ᵐ[volume]
      toEnergy units (registeredTrace_highBand (s.band j) (native R j u)) := by
    filter_upwards [hHigh] with k hk
    simp only [toEnergy, weightedAmp, hk]
  rw [← signedFreeNativeEnergyRep_norm z, ← xNorm_zero_eq_normAmp, xNorm_eq_of_ae 0 hEnergy,
    physicalTrace_highBand_toEnergy]
  exact ((physicalTrace_highBand_energy_le _ 0 hNative).2.trans hNativeBound).trans_eq
    (by rw [show Real.sqrt (4 : ℝ) = 2 by norm_num])

/-- The fitted native energy radius with one unit of room for the
localization germ has subpower growth on the shared clock. -/
theorem physicalTrace_registered_jet_label_cap_subpower (s : Schedule) :
    subpower atTop r (fun j => 2 * (r j ^ ScheduleInputs.exponent (s.m j) + 1) + 1) 0 := by
  refine tubeRatio_subpower_add (tubeRatio_subpower_mul (tubeRatio_subpower_const 2)
    (tubeRatio_subpower_add ?_ (tubeRatio_subpower_const 1))) (tubeRatio_subpower_const 1)
  intro ε hε
  have hDepth := (s.slow (fun j => (s.m j : ℝ)) (by simp)).1.eventually_ge_atTop ε⁻¹
  filter_upwards [hDepth] with j hj
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have hm : 0 ≤ (s.m j : ℝ) := Nat.cast_nonneg _
  have hShift : 0 < (s.m j : ℝ) + 16 := by positivity
  have hExp : ScheduleInputs.exponent (s.m j) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hInv := (inv_le_comm₀ hShift hε).mpr (show ε⁻¹ ≤ (s.m j : ℝ) + 16 by linarith)
    have hProd := (div_le_iff₀ hShift).mp (by simpa only [one_div] using hInv : 1 / ((s.m j : ℝ) + 16) ≤ ε)
    exact hProd.trans (mul_le_mul_of_nonneg_left (by nlinarith) hε.le)
  simpa only [abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _), zero_add] using
    Real.rpow_le_rpow_of_exponent_le hr hExp


/-- With the preselected early reference price paid, the integrated jet error
and its full label derivative decay faster than every fixed inverse radius
power on both the reference and fitted branches of the common clock. -/
theorem physicalTrace_registered_jet_rapid (a : QG.Canonical.BH.Pair J) :
    ∃ cost : ℕ → ℝ, (∀ m, 0 ≤ cost m) ∧
      ∀ {A : ScheduleInputs} {extra : StageSchedule A → ScheduleInputs}
        (D : RegisteredClockStarts a A extra) (N : ℕ),
      let s := D.schedule N
      (∀ᶠ j in atTop, cost (D.early.dyadicDepth j) ≤ s.band j) →
      ∀ (V : RegisteredFractionInstallation a s) {F : ℕ → Amp → ℝ} {order : ℕ}
        (_B : NativeCollarInstallationThrough order a V F) (P : FittedPath s a)
        (U : ∀ j, SignedFreeNativeEnergy (s.band j) → ℝ),
      (∀ j, ContDiff ℝ 2 (U j)) →
      ∀ C₁ C₂ : ℕ → ℝ, subpower atTop r C₁ 0 → subpower atTop r C₂ 0 →
      (∀ j w, ‖fderiv ℝ (U j) w‖ ≤ C₁ j) →
      (∀ j w, ‖iteratedFDeriv ℝ 2 (U j) w‖ ≤ C₂ j) →
      ∀ (i : Bool) (n : ℕ), ∀ᶠ R in atTop,
        ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, active R j →
        ∀ (hb : 2 ≤ s.band j) (f : Bool) (x : screenSpace), frameRep x =ᵐ[volume]
          native R j (regularHeatScheduledPath (referencePath a) P.z f i R t) →
        ∀ {ρ : ℝ}, 0 < ρ → ρ ≤ 1 →
        (∀ w ∈ ball (signedFreeNativeHighEnergy (s.band j) x) ρ, ∀ y ∉ closedBall (0 : Space3) (s.band j),
          physicalTraceRegisteredJetIntegrand (V.stage j) hb (U j) w y = 0) →
        let E := physicalTraceRegisteredJetDifference (V.stage j) hb (U j)
        DifferentiableAt ℝ E x ∧ ‖E x‖ + ‖fderiv ℝ E x‖ ≤
          (3 * (4 : ℝ)^n + 24) * (R^n)⁻¹ := by
  obtain ⟨cost, hCost, hSelected⟩ := physicalTrace_registered_reference_selected a
  refine ⟨cost, hCost, ?_⟩
  intro A extra D N s hPaid V F order B P U hU C₁ C₂ hC₁ hC₂ h₁ h₂ i n
  let M j := 2 * (r j ^ ScheduleInputs.exponent (s.m j) + 1) + 1
  let price j := physicalTrace_installedJetPrice (nativeRadialScalarStage (V.stage j)) (M j) (C₁ j) (C₂ j)
  have hM : subpower atTop r M 0 := physicalTrace_registered_jet_label_cap_subpower s
  have hPrice : subpower atTop r price 0 := physicalTrace_registered_jet_price_subpower V B hM hC₁ hC₂
  have hC₁₀ (j : ℕ) : 0 ≤ C₁ j := (norm_nonneg (fderiv ℝ (U j) 0)).trans (h₁ j 0)
  have hC₂₀ (j : ℕ) : 0 ≤ C₂ j := (norm_nonneg (iteratedFDeriv ℝ 2 (U j) 0)).trans (h₂ j 0)
  have hPriceLow : subpower atTop r (fun j => price j * s.band j ^ 2) 0 :=
    tubeRatio_subpower_mul hPrice (tubeRatio_subpower_pow (s.slow s.band (by simp)).2.1 2)
  have hLow := physicalTrace_registered_jet_two_scales D N n hPriceLow
  have hHigh := physicalTrace_registered_jet_two_scales D N n hPrice
  have hPr := eventually_active_stage_of_eventually
    (p := fun j _ => price j ≤ r j)
    ((hPrice 1 zero_lt_one).mono fun j h _ _ => by
      simpa only [zero_add, Real.rpow_one] using (le_abs_self _).trans h)
  filter_upwards [hSelected D N hPaid, physicalTrace_registered_fitted_tail P i (n+1),
    physicalTrace_registered_jet_label_cap D N P i, hLow, hHigh, hPr, eventually_gt_atTop (0 : ℝ)]
    with R hReference hFitted hCap hLo hHi hStage hR₀ t ht j hj hb f x hx ρ hρ hρ₁ hOutside E
  let b := s.band j
  let ir := (1 + (s.m j : ℝ) * Real.log (r j)) / r j ^ s.m j
  let hi := (b ^ (D.early.dyadicDepth j ^ 2))⁻¹
  let εFit := 6 * (R ^ (n+1))⁻¹
  have hM' : ‖signedFreeNativeHighEnergy b x‖ + ρ ≤ M j :=
    add_le_add (hCap t ht j hj f x hx) hρ₁
  have hTail (y : Space3) (hy : y ∈ closedBall (0 : Space3) b) :
      xNorm 0 (physicalTraceRegisteredComplement s j
        (DS.translate y (native R j (regularHeatScheduledPath (referencePath a) P.z f i R t)))) ≤
        b^2 * ir + hi + εFit := by
    have hy' : ‖y‖ ≤ b := by simpa only [mem_closedBall, dist_zero_right] using hy
    obtain ⟨hX, hEst⟩ := hReference j hj i t ht y hy'
    cases f
    · exact hEst.trans (le_add_of_nonneg_right (by dsimp only [εFit]; positivity))
    · exact (hFitted t ht j hj y _ hX hEst).2
  obtain ⟨hD, hDerr⟩ := physicalTrace_registered_jet_estimate_at V hb (U j) (hU j) x _ hx hρ
    hM' (hC₁₀ j) (hC₂₀ j) (h₁ j) (h₂ j) hOutside hTail
  refine ⟨hD, hDerr.trans ?_⟩
  change price j * (b^2 * ir + hi + εFit) ≤ _
  have hPaidLow : price j * b^2 * ir ≤ 2 * (4 : ℝ)^n * (R^n)⁻¹ := (hLo j hj).1
  have hPaidHigh : price j * hi ≤ (4 : ℝ)^n * (R^n)⁻¹ := (hHi j hj).2
  have hPaidFit : price j * εFit ≤ 24 * (R^n)⁻¹ := by
    refine (mul_le_mul_of_nonneg_right ((hStage j hj).trans hj.2) (by dsimp only [εFit]; positivity)).trans_eq ?_
    dsimp only [εFit]
    rw [pow_succ]
    field_simp
    ring
  rw [mul_add, mul_add, ← mul_assoc]
  linarith only [hPaidLow, hPaidHigh, hPaidFit]

end QG.Scalar.Fields
