import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Microscopic.PhysicalFillingCartesian

open QG.Scalar.Laboratory

open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Scattering (delaySectorFourier_product fourierInv_Lp_ae)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector chart)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp momentumAmp)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private dilationMap dilate_ae halfDensity dilatedValue from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private oneDateOnMomentumClosure oneDatePhysicalWord oneDateSpatialWord oneDateOrderedWord_rep
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedChart
open private momentumClosure chart_word physicalSource positionAmp
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private sectorRep from QG.Boson.Completion

open private LegLp FlatLp complexSpace flatCoordinate flatCoordinate_ae flatTensor flatTensor_ae
  flatTensor_fourierInv from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerFourierRead

private theorem filling_normalization (n : ℕ) {q : ℝ} (hq : 0 < q) :
    halfDensity (Position n) q⁻¹ * (q ^ (3 / 2 : ℝ)) ^ n = 1 := by
  have hDim : Module.finrank ℝ (Position n) = 3*n := by
    simp [Position, QG.ScalarModel.Axis, finrank_euclideanSpace, Fintype.card_prod, Nat.mul_comm]
  have hPow : (q ^ (3 / 2 : ℝ)) ^ n = Real.sqrt (q ^ (3*n)) := by
    rw [← Real.rpow_mul_natCast hq.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hq.le]
    congr 1
    push_cast
    ring
  rw [halfDensity, hDim, hPow, ← Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hq.le) _),
    ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, Real.sqrt_one]

private theorem fillingChartWord {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : Spins n)
    (w : Fin n → QG.Scalar.Binding.PressureFillingOneParticle.screened) :
    let q := ℓ / (2 * Real.pi)
    let hq : 0 < q := by positivity
    dilationMap (H := complexSpace) (inv_pos.mpr hq)
      (flatCoordinate σ (oneDatePhysicalWord hℓ w)) =
      flatTensor (fun j => 𝓕 (((w j).val (σ j)) : LegLp)) := by
  intro q hq
  let v : FlatLp n := flatCoordinate σ (oneDatePhysicalWord hℓ w)
  let f (j : Fin n) : LegLp := 𝓕 (((w j).val (σ j)) : LegLp)
  have hRep : v =ᵐ[volume] fun p => productSector (physicalSource ℓ ∘ w) (toShell p) σ :=
    (flatCoordinate_ae σ (oneDatePhysicalWord hℓ w)).trans
      ((toShell_preserving n).quasiMeasurePreserving.ae
        ((oneDateOrderedWord_rep _ _).mono fun _ hk => congrFun hk σ))
  apply Lp.ext
  filter_upwards [dilate_ae (H := complexSpace) (inv_pos.mpr hq) v,
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Position n))
      (inv_ne_zero hq.ne')).ae hRep, flatTensor_ae f (fun _ => EventuallyEq.rfl)] with p hp hV hf
  change dilationMap (H := complexSpace) (inv_pos.mpr hq) v p = flatTensor f p
  change v (q⁻¹ • p) = _ at hV
  have hShell : toShell (q⁻¹ • p) = q⁻¹ • toShell p := rfl
  rw [show dilationMap (H := complexSpace) (inv_pos.mpr hq) v p = _ from hp, hf]
  rw [dilatedValue, hV, hShell]
  simp only [productSector, Function.comp_apply, physicalSource, physicalAmp, dilate, momentumAmp,
    Pi.smul_apply, smul_smul, show (ℓ / (2 * Real.pi)) * q⁻¹ = 1 from mul_inv_cancel₀ hq.ne',
    one_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Complex.real_smul, ← Complex.ofReal_pow, ← mul_assoc, ← Complex.ofReal_mul, f]
  have hNorm : halfDensity (Position n) q⁻¹ * ((ℓ / (2 * Real.pi)) ^ (3 / 2 : ℝ)) ^ n = 1 :=
    filling_normalization n hq
  rw [hNorm, Complex.ofReal_one, one_mul]
  rfl

/-- Every spin component of the position chart is the Cartesian inverse Fourier
transform of the same half-density rescaling of the closed momentum sector. -/
theorem fillingChartFourier {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : Spins n)
    {u : PositionSector n} (hu : u ∈ momentumClosure hℓ n) :
    let q := ℓ / (2 * Real.pi)
    let hq : 0 < q := by positivity
    flatCoordinate σ (chart hℓ n u) =
      𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq) (flatCoordinate σ u)) := by
  intro q hq
  let F := (flatCoordinate σ).comp (chart hℓ n)
  let G := (Lp.fourierTransformₗᵢ (Position n) ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((dilationMap (H := complexSpace) (inv_pos.mpr hq)).toContinuousLinearMap.comp (flatCoordinate σ))
  refine oneDateOnMomentumClosure hℓ F G (fun w => ?_) hu
  change flatCoordinate σ (chart hℓ n (oneDatePhysicalWord hℓ w)) =
    𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq) (flatCoordinate σ (oneDatePhysicalWord hℓ w)))
  rw [fillingChartWord, flatTensor_fourierInv, chart_word hℓ]
  simp only [FourierTransform.fourierInv_fourier_eq]
  change flatCoordinate σ (oneDateSpatialWord w) = flatTensor (fun j => (w j).val (σ j))
  apply Lp.ext
  have hRep := (flatCoordinate_ae σ (oneDateSpatialWord w)).trans
    ((toShell_preserving n).quasiMeasurePreserving.ae
      ((oneDateOrderedWord_rep _ _).mono fun _ hk => congrFun hk σ))
  exact hRep.trans (flatTensor_ae _ (fun _ => EventuallyEq.rfl)).symm


end QG.Scalar.Microscopic.PhysicalFillingCartesian
