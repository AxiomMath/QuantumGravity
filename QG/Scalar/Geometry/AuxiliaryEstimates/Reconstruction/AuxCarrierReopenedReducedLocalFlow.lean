import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxCarrierReopenedReducedInputs
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierRealSymmetricFlow

/-! The actual real, symmetric local cutoff orbit at a reopened entrance. -/

noncomputable section
open Filter MeasureTheory Metric Set QG.ScalarModel QG.Canonical
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private contDiffAt_configurationSources from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderReducedFlow
open private cylinderStateCut cylinderCompressedField_cut_eq cylinderFlow_spatial_compatibility from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierCutoffReachedCriterion
open private carrierRescaledNorm from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierRescaledMonomial

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000

/-- The actual compressed orbit admits an entrance interval with both
signs, for every fixed cutoff. The compressed time block and the
physical spatial derivative equation use the affine configuration. -/
theorem exists_reopenedReduced_localFlow {c : Constants} (P : ReducedTaylorData c)
    (M : ReducedMassTaylor) :
    ∃ δ > 0, ∀ {Q t τ : ℝ} {v : CarrierData} {Z : ℝ → Development} {a : ℝ → Aux} {B W : ℝ≥0∞}
      {E : CarrierReopenedFourierEntrance c Q t τ v Z a B W}
      (R : CarrierReopenedReducedInputs E), ‖R.configuration‖ < δ → ∀ (n : ℕ)
      {ε H : ℝ}, 0 ≤ ε → ε ≤ 1 → 0 < H → ∀ {U : ℝ≥0∞}, W < U →
    ∃ r > 0, ∃ u : ℝ → CylinderReducedState,
      u 0 = Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k)) ∧
      ∀ s ∈ Ioo (-r) r,
        let A := configurationSources 2 n R.configuration (u s)
        HasDerivAt u (cylinderCompressedField P M 2 n Q R.configuration (u s)) s ∧
        (u s).FourierReal ∧ (u s).MetricSymmetric ∧
        P.Fits 2 A ∧ M.Fits 2 A ∧ ‖cylinderMassSource M 2 A‖ < 1/2 ∧
        (∀ k, cylinderCut n (u s k) = u s k) ∧
        (∀ (i : Axis) j, u s (.inr (i.succ,j)) = cylinderCut n (R.velocity (i.succ,j)) +
          cylinderCutDerivative Q n i (u s (.inl j))) ∧
        carrierReachedConfigurationHigh ε 5 n (u s) < H ∧
        (∀ k, carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u s (.inr k)) (l,ξ)) < U) := by
  obtain ⟨δ,hδ,hNear⟩ := Metric.mem_nhds_iff.mp (eventually_cylinderCompressed_nearFlat P M 2)
  refine ⟨δ,hδ,?_⟩
  intro Q t τ v Z a B W E R hSmall n ε H hε hε₁ hH U hWU
  let x₀ : CylinderReducedState := Sum.elim (fun _ => 0) (fun k => cylinderCut n (R.velocity k))
  let F := cylinderCompressedField P M 2 n Q R.configuration
  let A := configurationSources 2 n R.configuration
  have hBase : A x₀ = R.configuration := by
    funext j
    simp [A, x₀, configurationSources]
  have hCut₀ : (fun k => cylinderCut n (x₀ k)) = x₀ := by
    funext k
    cases k <;> simp [x₀, cylinderCut_idem]
  have hChart : ∀ᶠ w in 𝓝 x₀, P.Fits 2 (A w) ∧ M.Fits 2 (A w) ∧
      ‖cylinderMassSource M 2 (A w)‖ < 1/2 := by
    have hA : ContinuousAt A x₀ := (contDiffAt_configurationSources 2 n R.configuration x₀).continuousAt
    have hMem : A x₀ ∈ ball 0 δ := by simpa only [mem_ball, dist_zero_right, hBase] using hSmall
    exact (hA.eventually (isOpen_ball.mem_nhds hMem)).mono fun w hw => hNear hw
  obtain ⟨T,hT,u,h₀,hu⟩ := cylinderCut_local_flow n F x₀ (by
    rw [hCut₀]
    obtain ⟨hP,hM,hMass⟩ := hChart.self_of_nhds
    exact contDiffAt_cylinderCompressedField P M 2 n Q R.configuration hP hM (hMass.trans (by norm_num)))
  rw [hCut₀] at h₀
  have h₀Real : CylinderReducedState.FourierReal (u 0) ∧ CylinderReducedState.MetricSymmetric (u 0) := by
    rw [h₀]
    refine ⟨?_,?_,?_⟩
    · intro k
      cases k with
      | inl j => exact map_zero _
      | inr k => exact (cylinderRealityReflection_cut n _).trans (congrArg (cylinderCut n) (R.rate_real k))
    · intros
      rfl
    · intro b i j
      exact congrArg (cylinderCut n) (R.rate_symm b i j)
  have hI : ∀ᶠ s in 𝓝 (0 : ℝ), s ∈ Ioo (-T) T :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hT,hT⟩
  have hReal := eventually_cylinderCompressed_real_symmetric P M 2 n Q R.configuration u h₀Real
    R.config_real R.config_symm
    (by rw [h₀]; exact hChart.mono fun w hw => ⟨hw.1, hw.2.1, hw.2.2.trans (by norm_num)⟩)
    (hI.mono fun s hs => (hu s hs).2)
  have hCont := (hu 0 ⟨neg_lt_zero.mpr hT,hT⟩).2.continuousAt
  have hHnear : ∀ᶠ s in 𝓝 (0 : ℝ), carrierReachedConfigurationHigh ε 5 n (u s) < H := by
    have hZero : carrierReachedConfigurationHigh ε 5 n x₀ = 0 := by
      simp [carrierReachedConfigurationHigh, x₀]
    exact ((continuous_carrierReachedConfigurationHigh ε 5 n).continuousAt.comp hCont).eventually
      (gt_mem_nhds (show carrierReachedConfigurationHigh ε 5 n (u 0) < H by rwa [h₀,hZero]))
  have hVnear : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ k : ReducedRate,
      carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u s (.inr k)) (l,ξ)) < U := by
    apply eventually_all.mpr
    intro k
    have hApply : Continuous (fun w : CylinderReducedState => w (.inr k)) := continuous_apply _
    have hSlot : ContinuousAt (fun s => u s (.inr k)) 0 := hApply.continuousAt.comp hCont
    have hC : ContinuousAt (fun s => ‖cylinderCutRescaledWeight ε 5 n (u s (.inr k))‖ₑ) 0 :=
      continuous_enorm.continuousAt.comp <| (cylinderCutRescaledWeight ε 5 n).continuous.continuousAt.comp <|
        hSlot
    have hEntry : carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (u 0 (.inr k)) (l,ξ)) < U := by
      rw [h₀]
      change carrierRescaledNorm ε 5 (fun l ξ => cylinderCut n (cylinderCut n (R.velocity k)) (l,ξ)) < U
      rw [cylinderCut_idem]
      exact ((carrierRescaledNorm_cut_le ε 5 n _).trans (R.rate_price ε hε hε₁ 5 (by decide) k)).trans_lt hWU
    simp only [← enorm_cylinderCutRescaledWeight_eq_projected] at hEntry ⊢
    exact hC.eventually (gt_mem_nhds hEntry)
  have hChartU := hCont.eventually (show ∀ᶠ w in 𝓝 (u 0), P.Fits 2 (A w) ∧ M.Fits 2 (A w) ∧
    ‖cylinderMassSource M 2 (A w)‖ < 1/2 by rwa [h₀])
  obtain ⟨d,hd,hBalls⟩ := Metric.mem_nhds_iff.mp (hChartU.and (hReal.and (hHnear.and hVnear)))
  let r := min T d
  have hr : 0 < r := lt_min hT hd
  have hOrig (s : ℝ) (hs : s ∈ Ioo (-r) r) : s ∈ Ioo (-T) T :=
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hLocal (s : ℝ) (hs : s ∈ Ioo (-r) r) :=
    hBalls (show s ∈ ball 0 d by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨(neg_le_neg (min_le_right _ _)).trans_lt hs.1, hs.2.trans_le (min_le_right _ _)⟩)
  have hDeriv (s : ℝ) (hs : s ∈ Ioo (-r) r) : HasDerivAt u (F (u s)) s :=
    (hu s (hOrig s hs)).2.congr_deriv <|
      cylinderCompressedField_cut_eq P M 2 n Q R.configuration (u s)
        (funext (hu s (hOrig s hs)).1) ((hLocal s hs).1.2.2.trans (by norm_num))
  refine ⟨r,hr,u,h₀,fun s hs => ?_⟩
  obtain ⟨hChartS,hRealS,hHS,hVS⟩ := hLocal s hs
  exact ⟨hDeriv s hs,hRealS.1,hRealS.2,hChartS.1,hChartS.2.1,hChartS.2.2,(hu s (hOrig s hs)).1,
    fun i j => cylinderFlow_spatial_compatibility P M 2 n Q R.configuration R.velocity
      hr u h₀ hDeriv s hs j i, hHS,hVS⟩

end QG.Scalar.Geometry.AuxiliaryPrice
