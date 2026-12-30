import QG.Scalar.Fields.Newton.Angular.HighDirectionalLinear
import QG.Scalar.Fields.Newton.Angular.HighDirectionalMask
import QG.Scalar.Fields.Newton.Readings.HighPhasePlateau
import QG.Scalar.Fields.Newton.Angular.HighPriceCut

/-! Directional estimates and local support for the mass and soft profiles. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Geometry.Dirichlet
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (Design UpperMesh)
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The normalized free energy gives a common price for all directional
jets of the squared mass profile, including both weak test slots. -/
theorem high_directional_profile (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    (c : Constants) (k : ℕ) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    ∃ C > (0 : ℝ), ∀ {s : ℝ}, 1 ≤ s → ∀ (T : P →L[ℝ] E) {d : ℝ},
      (∀ z, ‖z‖ ≤ 12 → weakNorm (T z) ≤ d) → s * d ^ 2 ≤ B →
      ∀ u, ‖u‖ ≤ 1 → HighDirectionalJets k u T d
        (fun x => movingOrderedWaitTaylorMassProfile c a (s * strongFree x) ^ 2) C := by
  obtain ⟨K, hK, hFree⟩ := high_directional_free P k
  let g (p : Fin 1 → ℝ) := movingOrderedWaitTaylorMassProfile c a (p 0) ^ 2
  have hg : ContDiff ℝ ∞ g := by
    simpa only [g, one_mul, Function.comp_def] using
      (high_price_profile_smooth c ha 1).comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  obtain ⟨C, hC, hComp⟩ := high_directional_compact k (K * B)
    (mul_nonneg hK.le hB.le) hg
  refine ⟨C, hC, ?_⟩
  intro s hs T d hT hd u hu
  have hScaled : HighDirectionalJets k u T d (fun x => s * strongFree x) (K * B) := by
    refine ((hFree T hT u hu).const_mul s).mono ?_
    rw [abs_of_nonneg (zero_le_one.trans hs), mul_left_comm]
    exact mul_le_mul_of_nonneg_left hd hK.le
  exact hComp (f := fun _ : Fin 1 => fun x => s * strongFree x) (fun _ => hScaled)

/-- The squared mass profile vanishes on a neighborhood of each point
whose normalized free energy lies outside the closed shell. -/
theorem high_directional_profile_zero (c : Constants) {a : ℝ} (ha : 0 < a)
    (s : ℝ) (x : E) (hx : s * strongFree x ∉ Icc (c.mass * a / 2) (2 * (c.mass * a))) :
    (fun y => movingOrderedWaitTaylorMassProfile c a (s * strongFree y) ^ 2) =ᶠ[𝓝 x] 0 := by
  have hMass : 0 < c.mass * a :=
    mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hCont : ContinuousAt (fun y : E => s * strongFree y) x :=
    continuousAt_const.mul (strongFree_hasFDerivAt x).continuousAt
  have hOutside : ∀ᶠ y in 𝓝 x, s * strongFree y ∉ Icc (c.mass * a / 2) (2 * (c.mass * a)) :=
    hCont (isClosed_Icc.isOpen_compl.mem_nhds hx)
  filter_upwards [hOutside] with y hy
  have hZero : movingOrderedWaitTaylorMassProfile c a (s * strongFree y) = 0 := by
    by_contra hActive
    obtain ⟨hLower, hUpper⟩ := movingOrderedWaitTaylorMassProfile_support c ha hActive
    apply hy
    constructor <;> linarith only [hMass, hLower, hUpper]
  simp [hZero]

/-- At scales above the stage threshold, the first soft reading stays
below activation on a neighborhood of every point in the plateau ball. -/
theorem high_soft_mask_zero {c : Constants} {M : UpperMesh} (dsg : Design c M)
    (F : Profiles) (i : ℕ) (hj : 3 ≤ dsg.windows.stage (scale i))
    {L a : ℝ} (hL : 0 < L) (ha : 0 < a)
    (x : E) (hx : ‖x‖ ≤ (high_phase_plateau c ha).choose)
    (hScale : (4 * c.length ^ 2 / c.mass / (a / 8)) *
      (dsg.windows.stage (scale i) : ℝ) ^ 2 < L / scale i) :
    (fun y => highSoftMask a (fun p => highPhaseActivation dsg F i hL p.succ y)) =ᶠ[𝓝 x] 0 := by
  let f := highPhaseActivation dsg F i hL 1
  have hPlateau := (high_phase_plateau c ha).choose_spec.2 dsg F i hj hL x hx
  have hBelow : f x < a / 8 := lt_of_not_ge fun hReading => hScale.not_ge (hPlateau.2.1 hReading)
  have hCont : ContinuousAt f x := ((high_phase_activation dsg F i hj hL 1).1.1 x).continuousAt
  filter_upwards [hCont.eventually_lt continuousAt_const hBelow] with y hy
  have hZero : 8 * f y / a - 1 ≤ 0 :=
    sub_nonpos.mpr ((div_le_iff₀ ha).mpr (by linarith only [hy]))
  have hLambda : softLambda a (f y) = 0 := Real.smoothTransition.zero_of_nonpos hZero
  have hIndex : (0 : Fin 6).succ = (1 : Fin 7) := rfl
  simp [highSoftMask, hIndex, show highPhaseActivation dsg F i hL 1 y = f y from rfl, hLambda]

end QG.Scalar.Fields
