import QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
import QG.Scalar.Fields.Energy.Traces.RegularEnergyInverseShearAnnularPreparation
import QG.Scalar.Geometry.Radial.Mesh.RadialReferenceVelocityCorrection
import QG.Scalar.Geometry.MassVariation.MassRayActionVariation

/-! The prepared energy derivative on frequencies below the inverse shear. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
  QG.Scalar.Fields QG.Scalar.Geometry.Dirichlet
open private amplitude_translated from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private translate_affine lowEnergy_project_affine nativeLow_project_support
  energyNorm_hasDerivAt_affine taperedNativeEnergy_affine
  from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private strongRayAction_curve_hasDerivAt from QG.Scalar.Geometry.MassVariation.MassRayActionVariation
open private nativeAuxiliaryIncrement_zero' from
  QG.Scalar.Geometry.MassVariation.MassRayTranslatedEntranceResidual

private abbrev StrongAux := AuxiliarySlot → ScalarCompletion 6

private def lowTaperedEnergy {s : Schedule} {j : ℕ} (S : Stage s j) (v : Amp) : Amp :=
  toEnergy units (weightedAmp v fun k => S.taper ‖k‖)

private theorem lowTaperedEnergy_affine {s : Schedule} {j : ℕ} (S : Stage s j)
    (q v : Amp) (τ : ℝ) :
    lowTaperedEnergy S (q + τ • v) = lowTaperedEnergy S q + τ • lowTaperedEnergy S v :=
  taperedNativeEnergy_affine S q v τ

/-- For a direction wholly below the three-leg shear annulus, the
literal inverse shear has the same affine increment as the input ray.
Its base value continues to contain the entire annular shift. -/
theorem regularEnergyAnnularInverse_low_affine {c : Constants} {lo hi : ℝ}
    (A : RegularEnergyAnnularCubic c lo hi)
    {q v : Amp} (hq : Amplitude q) (hv : Amplitude v)
    {ρ : ℝ} (hρ : ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0) (τ : ℝ) :
    regularEnergyAnnularInverse A (q + τ • v) =
      regularEnergyAnnularInverse A q + τ • v := by
  have hRun : Amplitude (q + τ • v) := amplitude_add hq (amplitude_smul (τ : ℂ) hv)
  let B := regularEnergyAnnularBand lo hi
  have hSame : B.indicator (q + τ • v) = B.indicator q := by
    funext k
    by_cases hk : k ∈ B
    · have hband : lo ≤ ‖k‖ := hk.1
      rw [indicator_of_mem hk, indicator_of_mem hk]
      simp [hLow k (hρ.trans_le hband)]
    · rw [indicator_of_notMem hk, indicator_of_notMem hk]
  unfold regularEnergyAnnularInverse
  rw [regularEnergyAnnularShift_restrict A hRun, regularEnergyAnnularShift_restrict A hq, hSame]
  abel

/-- The low retained ray stays affine after the original annular inverse
shear and taper. Its prepared increment is the tapered physical tangent. -/
theorem regularEnergyPrepared_low_retained_affine {s : Schedule} {j : ℕ}
    (S : Stage s j) (hInstalled : ∀ w, Amplitude w →
      S.project w = nativeRadialPhysicalProject s j w) {lo hi : ℝ}
    (A : RegularEnergyAnnularCubic units lo hi)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 4 * ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x : Space3) (τ : ℝ) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
    let Z := S.project (DS.translate x z)
    let V := S.project (DS.translate x v)
    prepare (S.project (DS.translate x (z + τ • v))) =
      prepare Z + τ • toEnergy units (weightedAmp V fun k => S.taper ‖k‖) := by
  intro prepare Z V
  have hV (k : Space3) (hk : 4 * ρ < ‖k‖) : V k = 0 :=
    nativeLow_project_support S hInstalled (amplitude_translated hv x)
      (fun p hp => by simp [DS.translate, hLow p hp]) hk
  have hProject : S.project (DS.translate x (z + τ • v)) = Z + τ • V := by
    rw [translate_affine, lowEnergy_project_affine S
      (amplitude_translated hz x) (amplitude_translated hv x)]
  rw [hProject]
  change lowTaperedEnergy S (regularEnergyAnnularInverse A (Z + τ • V)) =
    lowTaperedEnergy S (regularEnergyAnnularInverse A Z) + τ • lowTaperedEnergy S V
  rw [regularEnergyAnnularInverse_low_affine A (stage_project_amplitude S _)
    (stage_project_amplitude S _) hρ hV, lowTaperedEnergy_affine]

/-- The free energy on a low direction has the same slope at the bare
and prepared points. Thus the physical flat subtraction is taken at
the prepared point, with the original annular inverse shear still
present there. -/
theorem regularEnergyPrepared_low_free_pair_eq {s : Schedule} {j : ℕ} (S : Stage s j)
    {lo hi : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    (q v : Amp) {ρ : ℝ} (hρ : ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0) :
    let V := toEnergy units (weightedAmp v fun k => S.taper ‖k‖)
    pairAmp (regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A) q) V =
      pairAmp (toEnergy units (weightedAmp q fun k => S.taper ‖k‖)) V := by
  intro V
  unfold pairAmp
  apply integral_congr_ae
  exact .of_forall fun k => by
    by_cases hk : ‖k‖ ≤ ρ
    · have hBand : ‖k‖ ∉ Icc lo hi := fun h => (hρ.trans_le' hk).not_ge h.1
      have hInv : regularEnergyAnnularInverse A q k = q k := by
        simp [regularEnergyAnnularInverse, regularEnergyAnnularShift_support A q k hBand]
      simp [regularEnergyInverseShearPrepare, toEnergy, weightedAmp, hInv]
    · simp [V, toEnergy, weightedAmp, hLow k (lt_of_not_ge hk)]

/-- On the very same prepared ray, the actual selected auxiliary germ
can be frozen for a first derivative. This uses the differentiability
of the full action in the independent free ray and all eight order-six
auxiliary slots, and stationarity at the prepared base. -/
theorem preparedScalar_stationarySlope_eq_frozen {Y V : Amp} {a : Aux} (solve : Amp → Aux)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ₀ : Z 0 = 0) (hZ : DifferentiableAt ℝ Z 0)
    (hGraph : ∀ᶠ τ in 𝓝 (0 : ℝ),
      solve (Y + τ • V) = strongRayAuxiliary a (τ,Z τ))
    (hStat : Energy.Stationary units Y 0 a)
    (hAction : DifferentiableAt ℝ (fun p : StrongRayParameter =>
      Energy.action units (Y + p.1 • V) 0 (strongRayAuxiliary a p)) 0) :
    HasDerivAt (fun τ : ℝ => Energy.action units (Y + τ • V) 0 (solve (Y + τ • V)))
      (deriv (fun τ : ℝ => Energy.action units (Y + τ • V) 0 a) 0) 0 := by
  let F (p : StrongRayParameter) :=
    Energy.action units (Y + p.1 • V) 0 (strongRayAuxiliary a p)
  have hAction' : DifferentiableAt ℝ F ((0 : ℝ), Z 0) := by
    simpa only [hZ₀, show ((0, 0) : StrongRayParameter) = 0 from rfl] using hAction
  have hStat' : Energy.Stationary units (Y + (0 : ℝ) • V) 0 (strongRayAuxiliary a (0, Z 0)) := by
    simpa only [zero_smul, add_zero, hZ₀, strongRayAuxiliary,
      nativeAuxiliaryIncrement_zero'] using hStat
  have hReduced := strongRayAction_curve_hasDerivAt hZ hAction' hStat'
  have hLine : HasDerivAt (fun τ : ℝ => ((τ,0) : StrongRayParameter)) (1,0) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 (0 : StrongAux))
  have hFrozen : HasDerivAt (fun τ : ℝ => Energy.action units (Y + τ • V) 0 a)
      (fderiv ℝ F 0 (1,0)) 0 := by
    have hD : HasFDerivAt F (fderiv ℝ F 0) 0 := hAction.hasFDerivAt
    have h := hD.comp_hasDerivAt_of_eq 0 hLine rfl
    simpa only [F, Function.comp_def, strongRayAuxiliary, nativeAuxiliaryIncrement_zero',
      add_zero] using h
  rw [hFrozen.deriv]
  refine (hReduced.congr_deriv (by rw [hZ₀]; rfl)).congr_of_eventuallyEq ?_
  filter_upwards [hGraph] with τ hτ
  rw [hτ]

/-- On a retained low ray the selected reduced-action derivative
minus the literal free derivative is the frozen-action derivative
minus the free derivative at the prepared base. -/
theorem regularEnergyPrepared_low_retained_sub_free_hasDerivAt
    {s : Schedule} {j : ℕ} (S : Stage s j)
    (hInstalled : ∀ w, Amplitude w → S.project w = nativeRadialPhysicalProject s j w)
    {lo hi : ℝ} (A : RegularEnergyAnnularCubic units lo hi)
    {z v : Amp} (hz : Amplitude z) (hv : Amplitude v)
    {ρ : ℝ} (hρ : 4 * ρ < lo) (hLow : ∀ k : Space3, ρ < ‖k‖ → v k = 0)
    (x : Space3) (solve : Amp → Aux) (a : Aux)
    (Z : ℝ → AuxiliarySlot → ScalarCompletion 6) (hZ₀ : Z 0 = 0) (hZ : DifferentiableAt ℝ Z 0) :
    let prepare := regularEnergyInverseShearPrepare S (regularEnergyAnnularInverse A)
    let q := S.project (DS.translate x z)
    let u := S.project (DS.translate x v)
    let y := prepare q
    let w := toEnergy units (weightedAmp u fun k => S.taper ‖k‖)
    let p (τ : ℝ) := S.project (DS.translate x (z + τ • v))
    (∀ᶠ τ in 𝓝 (0 : ℝ), solve (y + τ • w) = strongRayAuxiliary a (τ,Z τ)) →
    Energy.Stationary units y 0 a →
    DifferentiableAt ℝ (fun t : StrongRayParameter =>
      Energy.action units (y + t.1 • w) 0 (strongRayAuxiliary a t)) 0 →
    Amplitude (toEnergy units (weightedAmp q fun k => S.taper ‖k‖)) →
    Amplitude w →
    HasDerivAt (fun τ : ℝ =>
      Energy.action units (prepare (p τ)) 0 (solve (prepare (p τ))) -
        regularEnergyNativeFree S (p τ))
      (deriv (fun τ : ℝ => Energy.action units (y + τ • w) 0 a) 0 -
        2 * (pairAmp y w).re) 0 := by
  intro prepare q u y w p hGraph hStat hAction hq hw
  have hRed := preparedScalar_stationarySlope_eq_frozen solve Z hZ₀ hZ hGraph hStat hAction
  have hFree := regularEnergyNativeFree_hasDerivAt_affine S hq hw
  have hu (k : Space3) (hk : 4 * ρ < ‖k‖) : u k = 0 :=
    nativeLow_project_support S hInstalled (amplitude_translated hv x)
      (fun p hp => by simp [DS.translate, hLow p hp]) hk
  have hPair : pairAmp y w =
      pairAmp (toEnergy units (weightedAmp q fun k => S.taper ‖k‖)) w :=
    regularEnergyPrepared_low_free_pair_eq S A q u hρ hu
  have hAff (τ : ℝ) : p τ = q + τ • u := by
    dsimp only [p, q, u]
    rw [translate_affine, lowEnergy_project_affine S
      (amplitude_translated hz x) (amplitude_translated hv x)]
  rw [hPair]
  refine (hRed.sub hFree).congr_of_eventuallyEq (.of_forall fun τ => ?_)
  change Energy.action units (prepare (p τ)) 0 (solve (prepare (p τ))) -
    regularEnergyNativeFree S (p τ) =
      Energy.action units (y + τ • w) 0 (solve (y + τ • w)) -
        regularEnergyNativeFree S (q + τ • u)
  have hPrepared : prepare (p τ) = y + τ • w :=
    regularEnergyPrepared_low_retained_affine S hInstalled A hz hv hρ hLow x τ
  rw [hPrepared, hAff]

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
