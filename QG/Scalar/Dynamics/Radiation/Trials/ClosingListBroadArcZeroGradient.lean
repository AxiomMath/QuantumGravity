import QG.Scalar.Dynamics.Radiation.Trials.BroadTrialGradient
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
import QG.Scalar.Laboratory.Newton.Flow.NewtonFreeFlight
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! A vanishing leading profile improves the gradient bound on the signed path. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_nonneg)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open QG.Scalar.Laboratory (newton_free_flight_xNorm)
open private toEnergy_flight from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListReturn
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- When the leading profile vanishes, the gradient error on the whole arc is
quadratic in the share-weighted first-order remainder. -/
theorem broad_arc_zero_gradient (hG : BroadTrialEstimate S trial) {L b : ℕ → ℝ}
    {δ T : ℝ} {u : Amp} {y g : ℕ → ℝ → Amp}
    (hs : SmallSignal L b) (hδ : 0 < δ) (hu : u =ᵐ[volume] 0)
    (hFirst : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      xNorm m (toEnergy c (freeFlight (T-s) (toAmp c (y n s))) -
        b n • freeFlight T (toEnergy c u)) ≤
      C * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2))
    (hy : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      SmoothEnergy (y n s) ∧ BroadTrialGradient c (broadTrialEnergy S trial (L n)) (y n s) (y n s + g n s)) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      let G := freeFlight (T-s) (g n s)
      X 1 G ∧ xNorm 1 G ≤ C * (broadShareCost S.design.windows δ S.blocks.a L b n * (b n)^2)^2 := by
  obtain ⟨k, K, hK, ε, hε, hEstimate⟩ := hG 1
  obtain ⟨D, _, hSize⟩ := hFirst k
  let χ := broadShareCost S.design.windows δ S.blocks.a L b
  let R (n : ℕ) := χ n * (b n)^2
  have hχ (n : ℕ) : 1 ≤ χ n := broad_share_cost S.design.windows δ S.blocks.a L b n
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by
    simpa only [abs_zero] using (tendsto_nhds_of_tendsto_nhdsWithin hs.2).abs
  have hRate : Tendsto (fun n => (χ n)^2 * |b n|) atTop (𝓝 0) :=
    broad_share_rate hδ S.blocks.a_pos hs
  have hR : Tendsto R atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_)
      (Eventually.of_forall fun n => ?_) (by simpa only [mul_zero] using hRate.mul hAbs)
    · exact mul_nonneg (zero_le_one.trans (hχ n)) (sq_nonneg _)
    · have hSquare : χ n ≤ (χ n)^2 := by
        rw [pow_two]
        exact le_mul_of_one_le_left (zero_le_one.trans (hχ n)) (hχ n)
      calc
        R n ≤ (χ n)^2 * (b n)^2 := mul_le_mul_of_nonneg_right hSquare (sq_nonneg _)
        _ = (χ n)^2 * |b n| * |b n| := by rw [← sq_abs (b n)]; ring
  have hSmall : Tendsto (fun n => D * R n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hR.const_mul D
  have hEq (n : ℕ) (s : ℝ) :
      toEnergy c (freeFlight (T-s) (toAmp c (y n s))) - b n • freeFlight T (toEnergy c u)
        =ᵐ[volume] freeFlight (T-s) (y n s) := by
    rw [toEnergy_flight]
    filter_upwards [toEnergy_toAmp c (y n s), hu] with p hp hZero
    have hLead : (b n • freeFlight T (toEnergy c u)) p = 0 := by
      funext i
      simp [Pi.smul_apply, freeFlight, toEnergy, weightedAmp, hZero]
    rw [Pi.sub_apply, hLead, sub_zero]
    funext i
    simp only [freeFlight, congrFun hp i]
  refine ⟨K * D^2, mul_nonneg hK (sq_nonneg _), ?_⟩
  filter_upwards [hs.1.eventually hEstimate, hSize, hSmall.eventually_le_const hε, hy]
    with n hEstimateN hSizeN hSmallN hyN s hS
  obtain ⟨hSmooth, hGrad⟩ := hyN s hS
  have hYSize : xNorm k (y n s) ≤ D * R n := by
    rw [← newton_free_flight_xNorm k (T-s) (y n s), ← xNorm_eq_of_ae k (hEq n s)]
    exact hSizeN s hS
  have hDiff : y n s + g n s - y n s = g n s := by abel
  have hX := x_sub (hGrad.1 1) (hSmooth 1)
  have hBound := hEstimateN _ _ hSmooth hGrad (hYSize.trans hSmallN)
  rw [hDiff] at hX hBound
  dsimp only
  refine ⟨freeFlight_X (T-s) hX, ?_⟩
  rw [newton_free_flight_xNorm]
  calc
    _ ≤ K * (xNorm k (y n s))^2 := hBound
    _ ≤ K * (D * R n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hYSize 2) hK
    _ = _ := by rw [mul_pow, mul_assoc]

end QG.Scalar.Dynamics.Radiation
