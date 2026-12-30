import QG.Scalar.Geometry.MassVariation.MixedSelectedContinuity
import QG.Scalar.Geometry.Normalization.VacuumSourceCancellation
import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
import QG.Scalar.Integration.Calibration.RegisteredPrimalHessian

/-! The exact rigidity input suffices for the registered mixed covariance estimate. The
selected calibration lift is the original continuation solve. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite QG.Approximation Boson Witness
open Canonical Canonical.BH.Calibration QG.Geometry
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.PriorGaussian

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096

/-- The scalar vacuum rigidity hypothesis used by the mixed selected chart. -/
def MixedScalarRigidity : Prop :=
  ∀ h : Function3, ContDiff ℝ 4 h → (∀ x, 0 ≤ h x) →
    Tendsto h (Bornology.cobounded Space3) (𝓝 1) →
    (∀ i, MemLp (partialD h i) 2 volume) →
    (∀ x, 3 * (∑ i, (partialD h i x)^2) - 4 * h x * grad2 h x = 0) →
    h = 1

/-- The compact vacuum source cancellation supplies scalar rigidity for the same
nonnegative limit on spatial Lebesgue measure. -/
theorem mixedScalarRigidity : MixedScalarRigidity := by
  intro h hSmooth hNonneg hEnd hGrad hEquation
  exact conformal_eq_one_of_nonnegative_vacuum_polynomial hSmooth hNonneg hEquation hEnd hGrad

/-- Radius of signed stationarity and spatial action integrability in the
original amplitude coordinate. -/
def SelectedCovarianceSignedStationary (y : Amp) (solve : Amp → Aux) (v : Amp) (e : ℝ) : Prop :=
  ∀ t : ℝ, |t| < e / covarianceScale v →
    let u := packet y v t
    let b := solve u
    Energy.Stationary units u 0 b ∧
      Integrable (massRayDensity y solve v t) ∧
      Energy.action units u 0 b = ∫ x, massRayDensity y solve v t x

theorem selectedCovarianceSignedStationary_of_onBranch
    {y v : Amp} {a : Aux} {solve : Amp → Aux} {e : ℝ} {C : ℕ → ℝ}
    (hChart : Canonical.BH.onBranch y a 6 e C solve)
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) :
    SelectedCovarianceSignedStationary y solve v e := by
  intro t ht u b
  let s := covarianceScale v * t
  let w := toEnergy units (normalizedCovariance v)
  have hs : |s| < e := by
    dsimp only [s]
    rw [abs_mul, abs_of_pos (covarianceScale_pos v)]
    exact (lt_div_iff₀' (covarianceScale_pos v)).mp ht
  have hu : u = y + s • w := (packet_normalizedCovariance y v t).symm
  have hw := normalizedCovariance_smooth hv
  have hnear : xNorm 6 (u - y) < e := by
    rw [hu, add_comm y, add_sub_cancel_right, xNorm_smul s (hw 6)]
    exact (mul_le_mul_of_nonneg_left (normalizedCovariance_xNorm hv) (abs_nonneg s)).trans_lt
      (by simpa only [mul_one] using hs)
  have hstat := (hChart.2 u (fun m => x_add (hy m) (x_smul t (hv m))) hnear).1
  exact ⟨hstat, massDensity_integral hstat⟩

theorem selectedCovariancePrimalUniform_of_scalar_rigidity
    (hRigidity : MixedScalarRigidity)
    {y v : Amp} {a : Aux} {solve : Amp → Aux} {d : ℝ} {C : ℕ → ℝ}
    (hChart : Canonical.BH.onBranch y a 6 d C solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) :
    SelectedCovariancePrimalUniform y a solve v := by
  intro k ε hε
  simpa only [packet, spatialDerivative, List.foldr_nil] using
    onBranch_mixed_primal_uniform_of_scalar_rigidity hRigidity hChart hd hy
      (normalizedCovariance_smooth hv) (normalizedCovariance_xNorm hv) k [] (by simp) ε hε

section Continuation

variable {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}

theorem continuation_selectedCovariancePrimalUniform_of_scalar_rigidity
    (hRigidity : MixedScalarRigidity) (A : Canonical.BH.Continuation g J)
    {K : Set ℝ} (hK : IsCompact K) {p : Prior} (D : ∀ a n, Difference p n (A.tangent a p.date)) :
    ∀ a ∈ K, ∀ n, ∀ j : Fin (D a n).size,
      SelectedCovariancePrimalUniform (A.y a) (A.a a) (A.solve a) ((D a n).dir j) := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨C, hChart⟩, _⟩ := A.moves K hK
  intro a ha n j
  exact selectedCovariancePrimalUniform_of_scalar_rigidity hRigidity
    (hChart a (hKI ha)) hd (A.lift a).2.1 ((D a n).regular j).2

/-- Local domination along any smooth ray of the actual continuation. The
joint regularity radius and spatial envelope may depend on the direction. -/
theorem continuation_dominatedMassRay_of_scalar_rigidity
    (hRigidity : MixedScalarRigidity) (A : Canonical.BH.Continuation g J) (a : ℝ)
    {d : ℝ} {C : ℕ → ℝ} (hd : 0 < d)
    (hChart : Canonical.BH.onBranch (A.y a) (A.a a) 6 d C (A.solve a))
    {v : Amp} (hv : SmoothEnergy (toEnergy units v)) :
    DominatedMassRay (massRayDensity (A.y a) (A.solve a) v) := by
  let w := toEnergy units (normalizedCovariance v)
  have hw : SmoothEnergy w := normalizedCovariance_smooth hv
  have hn : xNorm 6 w ≤ 1 := normalizedCovariance_xNorm hv
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  obtain ⟨_, _, _, ρ, hρ, hjoint⟩ :=
    continuation_selected_mixed_entrance_of_scalar_rigidity hRigidity A a w hw hn hd hChart
  obtain ⟨R, m, hm, hcenter⟩ := continuation_centre_value_margin A a
  let r := min d ρ
  have hr : 0 < r := lt_min hd hρ
  have hsub : Metric.ball (0 : ℝ) r ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hnear (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) r) :
      xNorm 6 (A.y a + t • w - A.y a) < d := by
    rw [add_comm (A.y a), add_sub_cancel_right, xNorm_smul t (hw 6)]
    have ht' : |t| < r := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
    calc
      |t| * xNorm 6 w ≤ |t| * 1 := mul_le_mul_of_nonneg_left hn (abs_nonneg t)
      _ = |t| := mul_one _
      _ < r := ht'
      _ ≤ d := min_le_left _ _
  have hJ (q : AuxiliarySlot) : ContDiffOn ℝ 4 (fun p : ℝ × Space3 =>
      auxiliarySlot (A.solve a (A.y a + p.1 • w)) q p.2)
      (Metric.ball (0 : ℝ) r ×ˢ (univ : Set Space3)) :=
    ((hjoint q).of_le (by simp)).mono (prod_mono hsub subset_rfl)
  obtain ⟨L, hL, hvalues⟩ :=
    onBranch_ADMValue_timeJets_bounded hChart hy hw hn Metric.isOpen_ball hnear hJ
  apply onBranch_dominatedMassRay_of_valueJets hChart hd hy hv hr hm hL hJ (R := R)
  refine ⟨fun x => ?_, hvalues⟩
  simpa only [packet, zero_smul, add_zero, hChart.1] using hcenter x

private theorem exists_selectedCalibrationBranch
    (hRigidity : MixedScalarRigidity) (A : Canonical.BH.Continuation g J) (a : ℝ) :
    ∃ M : Branch (A.y a) (A.a a), M.lift = A.solve a := by
  obtain ⟨I, _, _, hI, _, _, _, d, hd, _, _, _, ⟨C, hChart⟩, _⟩ :=
    A.moves ({a} : Set ℝ) isCompact_singleton
  have h := hChart a (hI (mem_singleton a))
  exact ⟨calibrationBranch_onBranch h hd (A.lift a).2.1
    (fun _ _ hv => continuation_dominatedMassRay_of_scalar_rigidity hRigidity A a hd h hv), rfl⟩

/-- The calibration branch at each date uses the exact continuation solve
and the raywise dominated mass proved from the mixed selected germ. -/
def selectedMixedCalibrationBranch
    (hRigidity : MixedScalarRigidity) (A : Canonical.BH.Continuation g J) (a : ℝ) :
    Branch (A.y a) (A.a a) :=
  Classical.choose (exists_selectedCalibrationBranch hRigidity A a)

theorem selectedMixedCalibrationBranch_lift
    (hRigidity : MixedScalarRigidity) (A : Canonical.BH.Continuation g J) (a : ℝ) :
    (selectedMixedCalibrationBranch hRigidity A a).lift = A.solve a :=
  Classical.choose_spec (exists_selectedCalibrationBranch hRigidity A a)

end Continuation

section Registered

variable {c : Constants} {P : WeightedAxes} {m k : ℕ → ℕ}
    {F : FactorFamily (elementaryBoundary c)}
    {p : CutPlan F.finalLaws P m} {q : CutPlan F.stopLaws P k}
    {o s : OperatingData completedHilbert} {J : ℝ} {prior : Prior} {barrier : Barrier}
    (B : Canonical.BH.System (Fields.field F.finalLaws p o) (registeredFactors F p o) J barrier)
    (h : RegisteredPair F p q o s)
    (D : ∀ i a n, Difference prior n ((B.pair.ref i).evolution.tangent a prior.date))
    (v : Bool → ℝ → ℕ → Amp)
    (hScale : ∀ i a n, scaleGen (toAmp units ((B.pair.ref i).evolution.y a)) (v i a n))
    (hSmooth : ∀ i a n, SmoothEnergy (toEnergy units (v i a n)))

/-- The same selected Gaussian has the original signed covariance Hessian
and the exact unit-mass coefficient on both compact date sets. The common
chart parameter gives an original-coordinate radius for stationarity;
the calibration branch uses the raywise action germs. -/
theorem RegisteredPair.pairedGaussian_covarianceCoefficient_of_scalar_rigidity
    (hRigidity : MixedScalarRigidity) (K : Bool → Set ℝ) (hK : ∀ i, IsCompact (K i)) :
    let M := fun i a (_ : ℕ) => selectedMixedCalibrationBranch hRigidity (B.pair.ref i).evolution a
    let U := RegisteredPair.pairedPhysicalGaussianControlsOfScaleGen B h D M v hScale hSmooth
    let shift := RegisteredPair.pairedGaussianRecentering B h D M v hScale hSmooth
    ∃ e > (0 : ℝ), ∃ C : Bool → ℕ → ℝ, ∃ I : Set ℝ,
      IsOpen I ∧ I.OrdConnected ∧ (∀ i, K i ⊆ I) ∧ ∀ i,
      let A := (B.pair.ref i).evolution
      (∀ a ∈ I, Canonical.BH.onBranch (A.y a) (A.a a) 6 e (C i) (A.solve a)) ∧
      ∀ a ∈ K i, ∀ n,
        let T := U i a n
        let H := selectedCovarianceDensityHessian (D i a n) (A.y a) (A.solve a)
        (∀ j : Fin (D i a n).size,
          SelectedCovarianceSignedStationary (A.y a) (A.solve a) ((D i a n).dir j) e) ∧
        T.diff.contract T.mass.hessian = H ∧ multiplier T.diff T.mass = -H / 2 ∧
        ∀ R > (0 : ℝ),
          let s₀ := shift i a n R
          let f := R • dilate (length c R) (toAmp units (A.y a))
          calibrationCovarianceRemainder T (lateShear c) completedSectors whiteBasis R s₀ =
            R * (staticCalibrationMean (lateShear c) completedSectors whiteBasis
                  (calibrationUnloaded T R s₀) f (dilate (length c R) s₀) -
                staticCalibrationGround (x := finalCut F p o) (lateShear c)
                  completedSectors whiteBasis f) - c.mass * (H / 2) := by
  intro M U shift
  obtain ⟨e, he, C, I, hOpen, hOrd, hKI, hData⟩ :=
    RegisteredPair.pairedGaussian_covarianceCoefficient_of_primalUniform B h D M v hScale hSmooth K hK
      (fun i a ha n j _ => continuation_selectedCovariancePrimalUniform_of_scalar_rigidity
        hRigidity (B.pair.ref i).evolution (hK i) (D i) a ha n j)
      (fun i a _ n j _ => by
        rw [show (M i a n).lift = (B.pair.ref i).evolution.solve a from
          selectedMixedCalibrationBranch_lift hRigidity (B.pair.ref i).evolution a])
  refine ⟨e, he, C, I, hOpen, hOrd, hKI, fun i => ⟨(hData i).1, ?_⟩⟩
  intro a ha n T H
  obtain ⟨_, hH, hCoefficient, hRemainder⟩ := (hData i).2 a ha n
  have hMass : Energy.action units ((B.pair.ref i).evolution.y a) 0
      ((B.pair.ref i).evolution.a a) = 1 :=
    Canonical.BH.represents.energy ((B.pair.ref i).evolution.lift a)
  refine ⟨fun j => selectedCovarianceSignedStationary_of_onBranch
    ((hData i).1 a (hKI i ha)) ((B.pair.ref i).evolution.lift a).2.1
    ((D i a n).regular j).2, hH, ?_, hRemainder⟩
  simpa only [hMass, mul_one] using hCoefficient

end Registered

end QG.Scalar.Integration
