import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierFirstFlightCommutedPhysical
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedLocalizedMean

/-! From the original commuted source to the physical reopened phase mean. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.Canonical
open scoped ENNReal Interval Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

set_option maxRecDepth 6500
set_option maxHeartbeats 9500000

/-- The original affine comparison inherits the ordinary quadratic
mean entrance price and the commuted forcing estimate on its own
cutoffs. The static spatial entrance enters the flat-wave source. -/
theorem CarrierUncutComparison.axis_timeMean_norm_le_of_commuted_source
    {c : Constants} {P : ReducedTaylorData c} {M : ReducedMassTaylor}
    {Q ρ S K η : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
    {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
    (C : CarrierUncutComparison S K U u)
    (hOrd : CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state)
    (hCutOrd : ∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n))
    (G : ReducedRate → ModeDensity)
    (hG : ∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2)
    {L₀ : ℝ≥0∞} (hL₀ : L₀ < ∞) (hSlow : ∀ j, CarrierSlowBound Q 1 (G (0,j)) L₀)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSource : ∀ᶠ n : ℕ in atTop, ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      let F := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M 2 n Q a (u n t) j +
          ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j)))
      |carrierRealMean n F 0 x| ≤ A ∧ ‖carrierCutRealMeanGradient n F (0,x)‖ ≤ B) :
    ∀ t ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      ‖iteratedDeriv d (fun r : ℝ =>
        carrierMeanReadout (fun l k => U.state t (.inr (0,j)) (l,k)) (x + r • axis i)) 0‖ ≤
      ‖(auxFourierNormalization : ℂ)‖ * L₀.toReal + ρ * (A + ρ * B) := by
  apply C.axis_timeMean_norm_le_of_commuted_cutoff hOrd hCutOrd
  filter_upwards [hSource,C.reached,C.chart] with n hn hReached hChart
  intro t ht j x i d hd
  have ht' := abs_lt.mpr ht
  let T := (|t|+ρ)/2
  have hT : |t| < T := by dsimp only [T]; linarith
  have hTR : T < ρ := by dsimp only [T]; linarith
  have hTρ : Icc (-T) T ⊆ Ioo (-ρ) ρ :=
    fun _ hr => ⟨(neg_lt_neg hTR).trans_le hr.1,hr.2.trans_lt hTR⟩
  have hTime : uIcc 0 t ⊆ Ioo (-ρ) ρ :=
    ordConnected_Ioo.uIcc_subset ⟨by linarith [abs_nonneg t],by linarith [abs_nonneg t]⟩ ht
  obtain ⟨b,hb,hb₁,hb₂⟩ := carrierCut_axis_entrance_majorant Q n i d (hd.trans (by decide))
    (v₀ (0,j)) (G (0,j)) (hG (0,j)) hL₀ (hSlow j)
  have h := carrierCompressed_axis_timeMean_le_of_commuted_source P M 2 n Q a (u n) v₀ j
    hT hTR x i d hReached.1 (fun r hr => by
      have hIdx := Ioo_subset_Icc_self (hTρ hr)
      obtain ⟨hP,hM,hm⟩ := hChart r hIdx
      exact ⟨(hReached.2 r hIdx).1.flow,hP,hM,hm.le,fun b => (hReached.2 r hIdx).2 j b⟩)
    hb hb₁ A B (fun r hr y => hn r (hTime hr) j y i d hd)
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left hb₂ (norm_nonneg _)) ?_)
  exact mul_le_mul_of_nonneg_right ht'.le (add_nonneg hA (mul_nonneg (by linarith [abs_nonneg t]) hB))

/-- The exact physical phase mean of the reopened time rate has the
old uncut derivative price plus the literal order-20 reopening error.
This is the readout appearing before multiplication by a spatial bump. -/
theorem exists_eventually_reopened_physical_mean_derivatives_of_commuted_source
    {c : Constants} {J : ℝ≥0∞} (hJ : J < ∞)
    {η β ξ α κ : ℝ} (hα : 0 ≤ α) (hα₁ : α < 1/2) (hβ : β ≤ α) (hξ : ξ ≤ α)
    (hκ : κ < 1/2) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ S : ℝ in atTop,
    ∀ {P : ReducedTaylorData c} {M : ReducedMassTaylor}
      {Q ρ t τ K : ℝ} {a : ReducedComponent → HarmonicLp 1} {v₀ : ReducedRate → CylinderL2}
      {U : CarrierUncutEvolution c P M Q ρ a v₀} {u : ℕ → ℝ → CylinderReducedState}
      (_C : CarrierUncutComparison S K U u)
      (_hOrd : CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) U.state)
      (_hCutOrd : ∀ᶠ n : ℕ in atTop, CarrierOrdinaryFortyFour S η (Icc (-ρ) ρ) (u n))
      (G : ReducedRate → ModeDensity),
    (∀ k, ⇑(v₀ k) =ᵐ[phaseFrequencyMeasure] fun p => G k p.1 p.2) →
    (∀ (i : Axis) j l, (fun k => v₀ (i.succ,j) (l,k)) =ᵐ[volume]
      phaseModeDerivative Q i (sourceDensity 2 (a j)) l) →
    ∀ {L₀ : ℝ≥0∞}, L₀ < ∞ → (∀ j, CarrierSlowBound Q 1 (G (0,j)) L₀) →
    t+1 ∈ Ioo (-ρ) ρ →
    ∀ {v : CarrierData}, RestartInput S ξ v →
    ∀ {Z : ℝ → Development} (F : CarrierOfferFourierReopening c S Q β κ J v Z t)
      {E₀ W : ℝ≥0∞} (E : CarrierReopenedFourierEntrance c Q t τ v Z F.auxiliary E₀ W),
    W < ∞ →
    (∀ θ x j, carrierField (Z θ) j =ᶠ[𝓝 ((t,x) : ScalarModel.Four)] carrierField (U.canonicalDevelopment θ) j) →
    (∀ θ, HasDensityCauchyJet c (fun x => offerDensityValues (Z θ) (t,x))
      (fun x => offerDensityRates c (Z θ) (t,x)) (fun x => (Z θ).2 (t,x)) t (Z θ)) →
    ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
    (∀ᶠ n : ℕ in atTop, ∀ s ∈ Ioo (-ρ) ρ, ∀ j x i (d : ℕ), d ≤ 11 →
      let H := fun _ : ℝ => carrierCutAxisJet n i d
        (cylinderCompressedWaveForcing P M 2 n Q a (u n s) j +
          ∑ b : Axis, cylinderCutDerivative Q n b (v₀ (b.succ,j)))
      |carrierRealMean n H 0 x| ≤ A ∧ ‖carrierCutRealMeanGradient n H (0,x)‖ ≤ B) →
    ∀ j x i (d : ℕ), d ≤ 11 →
      ‖iteratedDeriv d (fun s : ℝ => (carrierPhaseMean (2 * Real.pi)
        (fun θ => d4 (carrierField (E.extension θ) j) 0 (τ, x + s • axis i)) : ℂ)) 0‖ ≤
      ‖(auxFourierNormalization : ℂ)‖ * L₀.toReal + ρ * (A + ρ * B) + D*(S^α * weakScale S^2) := by
  obtain ⟨D,hD,hChange⟩ := eventually_reopened_signed_mean_derivatives_of_old hJ hα hα₁ hβ hξ hκ
  refine ⟨D,hD,?_⟩
  filter_upwards [hChange] with S hS
  intro P M Q ρ t τ K a v₀ U u C hOrd hCutOrd G hG hGrad L₀ hL₀ hSlow ht v hv Z F E₀ W E hW hGerm hOld
    A B hA hB hSource j x i d hd
  let V (k : ReducedRate) : ModeDensity := fun l q => U.state (t+1) (.inr k) (l,q)
  have hV (k : ReducedRate) (l : ℤ) : Measurable (V k l) :=
    (Lp.stronglyMeasurable (U.state (t+1) (.inr k))).measurable.comp (measurable_const.prodMk measurable_id)
  have hOrdV := hOrd.rate_modeSourceNorm_lt_top (Ioo_subset_Icc_self ht)
  have hCap := C.axis_timeMean_norm_le_of_commuted_source hOrd hCutOrd G hG hL₀ hSlow
    hA hB hSource (t+1) ht j x i d hd
  have h := hS hv F E hW hOld V hV hOrdV (C.canonicalRate_readout hGrad ht Z hGerm)
    j x i d (hd.trans (by decide)) _ hCap
  simpa only [E.timeMean_readout hW j] using h

end QG.Scalar.Geometry.AuxiliaryPrice
