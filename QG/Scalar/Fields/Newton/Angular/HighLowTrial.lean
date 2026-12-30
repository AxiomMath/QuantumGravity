import QG.Scalar.Fields.Newton.Angular.HighLowRow
import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowDuality

/-! Uniform infrared price for the nonlinear forcing of the
selected signed bank, with arbitrary valid test directions. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry (coordinates_norm_le_xNorm)
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

private theorem low_trial_row {c : Constants} {M : UpperMesh} {a C₀ : ℝ} {x : Realized c}
    {k : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a k} (P : EinsteinStages A (fun j => b j) ℓ C₀)
    (hP : P.controls) (hC₀ : 0 < C₀)
    (hRadius : 3 * Real.sqrt (c.mass*a) ≤ (high_price_edge c).choose)
    (hWidth : Tendsto ℓ atTop atTop)
    (hScale : ∀ᶠ j : ℕ in atTop, (4*c.length^2/c.mass/(a/8))*(j:ℝ)^2 ≤ ℓ j)
    (hAngular : HighTrialAngular d P) :
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ᶠ i : ℕ in atTop,
      ∀ {L : ℝ} (hL : 0 < L), 1 ≤ L / scale i →
      let V := highTrialRow d P hL i
      NewtonKernelPair V ∧
      ∀ {y : Amp} {t I : ℝ}, X 2 y → weakNorm (newtonPoint y) ≤ t → ‖newtonPoint y‖ ≤ t →
        t ≤ ρ → t ≤ I →
        Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ I →
        ∀ {u : ℝ}, u ∈ Ioc (0:ℝ) 1 → ∀ {v : Amp}, X 2 v → (∀ k, u ≤ ‖k‖ → v k = 0) →
        |fderiv ℝ V (newtonPoint y) (newtonPoint v)| ≤ D*t*I*Real.sqrt u*normAmp v := by
  obtain ⟨ρ,D,hρ,hD,hPhysical⟩ := high_low_row c A.a_pos hC₀ P.positive
  have hTop : Tendsto (fun i => d.windows.stage (scale i)) atTop atTop :=
    d.windows.unbounded.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))
  have hUnit := min_le_left (1:ℝ) (newtonPhaseRadius c a)
  refine ⟨ρ,D,hρ,hD,?_⟩
  filter_upwards [eventually_ge_atTop k,hTop.eventually hPhysical,hTop.eventually hScale,
    high_phase_row d P hWidth hRadius (min_le_right _ _) hUnit] with i hi hEstimate hWide hRow
  intro L hL hs V
  obtain ⟨u,hBand,_,hj,_,hEq,_,_,hCorr,_⟩ := hRow hL hs
  let j := d.windows.stage (scale i)
  let J : {j : ℕ // P.first ≤ j} := ⟨j,hj⟩
  have hV : (fun z => movingOrderedWaitTaylorMassProfile c a
      (L / scale i * strongFree z)^2 * u z) = V :=
    (funext hEq).trans (high_trial_row_eq d P hL hi hj).symm
  have hPrice : HighPhasePrice {z : E | ‖z‖ ≤ min 1 (newtonPhaseRadius c a)} V :=
    hV ▸ high_price_cut c A.a_pos (L / scale i) hUnit hBand.1
  refine ⟨hPrice.1,?_⟩
  have hb : 1 ≤ (b j : ℝ) := Nat.one_le_cast.mpr
    (Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp (P.lower j hj)).ne')
  dsimp only [V]
  rw [high_trial_row_eq d P hL hi hj]
  intro y t I hy hWeak hStrong ht htI hWeight hInverse u hu v hv hSupport
  exact hEstimate d A.profiles i rfl (congrArg CellRegion.Profiles.step P.profiles)
    (congrArg CellRegion.Profiles.turn P.profiles) (congrArg CellRegion.Profiles.lambda P.profiles)
    hL (P.start.trans hj) (P.lower j hj) (P.upper j hj) (P.widths j hj) hb hs hWide
    (P.words J) (hP J) (hAngular J) hCorr.1.smooth
    hy hWeak hStrong ht htI hWeight hInverse hu hv hSupport

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)

include ha hWide hAngular

/-- The price on every low ball is uniform over the live list and is
proportional to the order-two size and inverse-frequency bound. -/
theorem high_low_trial :
    ∃ ρ D : ℝ, 0 < ρ ∧ 0 < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (hL : 0 < L) {e : ℝ} {B : Finset ℕ}, e ≤ c.mass*S.blocks.a/4 →
      L^(99/100:ℝ) ≤ L*e → HighLive (c.mass*S.blocks.a) (L*e) B →
      NewtonKernelPair (highBank S trial hL B) →
      ∀ {y g : Amp} {t I : ℝ}, X 2 y → X 2 g →
        newtonPoint g = newtonGradient (highBank S trial hL B) (newtonPoint y) →
        xNorm 2 y ≤ t → t ≤ ρ → t ≤ I → Amplitude (weightAmp newtonInverseFrequency y) →
        normAmp (weightAmp newtonInverseFrequency y) ≤ I →
        ∀ u ∈ Ioc (0:ℝ) 1, normAmp ((Metric.ball (0 : Space3) u).indicator g) ≤
          D*t*I*Real.sqrt u := by
  obtain ⟨ρ,D,hρ,hD,hRows⟩ := low_trial_row S.design trial.stages trial.controls trial.positive
    (high_flight_size ha) trial.width
    (((high_cone_dilation c _).and hWide).mono fun _ h => h.1.trans h.2) hAngular
  have hMass : 0 < c.mass*S.blocks.a := mul_pos (planck_pos c) S.blocks.a_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp hRows
  refine ⟨ρ,2*D,hρ,by positivity,?_⟩
  filter_upwards [high_live_scales hMass N] with L hLiveScale
  intro hL e B he hClock hLive hBank y g t I hy hg hRep hStrong ht htI hw hI u hu
  have hs := hLiveScale he hClock hLive
  have hRow (i : ℕ) (hi : i ∈ B) := hN i (hs i hi).1 hL (hs i hi).2
  have hCard : (B.card:ℝ) ≤ 2 := by exact_mod_cast hLive.card hMass
  have hd : weakNorm (newtonPoint y) ≤ t := by
    rw [newton_point_eq hy,weakNorm_physical]
    exact (amplitude_norm_of_order hy).2.trans hStrong
  have hp : ‖newtonPoint y‖ ≤ t := by
    rw [newton_point_eq hy]
    exact (coordinates_norm_le_xNorm hy).trans hStrong
  have ht₀ : 0 ≤ t := (xNorm_nonneg 2 y).trans hStrong
  have hI₀ : 0 ≤ I := ht₀.trans htI
  refine newton_low_duality hg (by positivity) ?_
  intro v hv hSupp
  rw [hRep,← (hBank (newtonPoint y)).fderiv]
  unfold highBank
  rw [fderiv_fun_sum (fun i hi => ((hRow i hi).1 (newtonPoint y)).differentiableAt),sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hPrice : 0 ≤ D*t*I*Real.sqrt u*normAmp v :=
    mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ _i ∈ B, D*t*I*Real.sqrt u*normAmp v :=
      Finset.sum_le_sum fun i hi => (hRow i hi).2 hy hd hp ht htI hw hI hu hv hSupp
    _ = (B.card:ℝ) * (D*t*I*Real.sqrt u*normAmp v) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 * (D*t*I*Real.sqrt u*normAmp v) := mul_le_mul_of_nonneg_right hCard hPrice
    _ = _ := by ring

end QG.Scalar.Fields
