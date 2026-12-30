import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedPositionRead
import QG.Boson.AnnularTests.Scalar
import QG.Scalar.Scattering.Delay.DelaySectorFourier
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp

/-! Identification of the canonical three-particle read with the joint
Fourier transform on the original Cartesian scalar coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical ContDiff FourierTransform SchwartzMap

namespace QG.Scalar.Laboratory

open QG.Canonical.RadialDelay (Position)
open QG.Scalar.Scattering (delaySectorFourier_product fourierInv_Lp_ae)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (PositionSector chart)
open QG.Scalar.Binding.PressureFillingOneParticle (physicalAmp momentumAmp)
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private scalarTensor scalarProduct_coe from QG.Boson.AnnularTests.Scalar
open private delaySectorMomentum_integrable delaySectorMomentum_memLp
  from QG.Scalar.Scattering.Delay.DelaySectorFourier
open private dilationMap dilate_ae halfDensity dilatedValue from QG.Scalar.BlackHoles.Evaporation.Clock.ClockAngularFourierLp
open private oneDateOnMomentumClosure oneDatePhysicalWord oneDateSpatialWord oneDateOrderedWord_rep
  from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkedChart
open private momentumClosure chart_word physicalSource positionAmp
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private sectorRep from QG.Boson.Completion

private abbrev LegLp := Lp ℂ 2 (volume : Measure Space3)
private abbrev FlatLp (n : ℕ) := Lp ℂ 2 (volume : Measure (Position n))
private abbrev complexSpace : Hilbert := ⟨ℂ⟩

private def positionFlatten (n : ℕ) :
    Lp ℂ 2 (volume : Measure (Shell n)) →ₗᵢ[ℂ] FlatLp n :=
  Lp.compMeasurePreservingₗᵢ ℂ toShell (toShell_preserving n)

private def flatTensor {n : ℕ} (v : Fin n → LegLp) : FlatLp n :=
  positionFlatten n (scalarTensor n v)

private theorem flatTensor_continuous (n : ℕ) : Continuous (flatTensor (n := n)) :=
  (positionFlatten n).continuous.comp (scalarTensor n).cont

private theorem flatTensor_ae {n : ℕ} (v : Fin n → LegLp) {f : Fin n → Space3 → ℂ}
    (h : ∀ j, v j =ᵐ[volume] f j) :
    flatTensor v =ᵐ[volume] fun p => ∏ j, f j (toShell p j) := by
  have hF : scalarTensor n v =ᵐ[volume] fun k : Shell n => ∏ j, f j (k j) := by
    filter_upwards [scalarProduct_coe v, Measure.ae_eq_pi h] with k hk hEq
    change scalarTensor n v k = _ at hk
    rw [hk]
    exact Finset.prod_congr rfl fun j _ => congrFun hEq j
  exact (Lp.coeFn_compMeasurePreserving _ (toShell_preserving n)).trans
    ((toShell_preserving n).quasiMeasurePreserving.ae hF)

private theorem flatTensor_fourierInv {n : ℕ} (v : Fin n → LegLp) :
    𝓕⁻ (flatTensor v) = flatTensor (fun j => 𝓕⁻ (v j)) := by
  let S : Set LegLp :=
    {v | ∃ f : Space3 → ℂ, v =ᵐ[volume] f ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f}
  have hDense : Dense (univ.pi fun _ : Fin n => S) :=
    dense_pi univ fun _ _ => Lp.dense_hasCompactSupport_contDiff (by decide)
  have hClosed : IsClosed {v : Fin n → LegLp | 𝓕⁻ (flatTensor v) = flatTensor (fun j => 𝓕⁻ (v j))} :=
    isClosed_eq ((Lp.fourierTransformₗᵢ (Position n) ℂ).symm.continuous.comp
      (flatTensor_continuous n)) ((flatTensor_continuous n).comp
      (continuous_pi fun j => (Lp.fourierTransformₗᵢ Space3 ℂ).symm.continuous.comp (continuous_apply j)))
  apply hClosed.closure_subset_iff.2 _ (hDense v)
  intro u hu
  choose f hf hCompact hSmooth using fun j => hu j (mem_univ j)
  let G (p : Position n) := ∏ j, f j (toShell p j)
  have h₁ (j : Fin n) : Integrable (f j) :=
    (hSmooth j).continuous.integrable_of_hasCompactSupport (hCompact j)
  have h₂ (j : Fin n) : MemLp (f j) 2 volume := (Lp.memLp (u j)).ae_eq (hf j)
  have hG := delaySectorMomentum_memLp h₂
  have hG' : flatTensor u = hG.toLp G :=
    Lp.ext ((flatTensor_ae u hf).trans hG.coeFn_toLp.symm)
  have hLeg (j : Fin n) : (𝓕⁻ (u j) : LegLp) =ᵐ[volume] 𝓕⁻ (f j) := by
    rw [Lp.ext ((hf j).trans (h₂ j).coeFn_toLp.symm)]
    exact fourierInv_Lp_ae (h₁ j) (h₂ j)
  change 𝓕⁻ (flatTensor u) = flatTensor (fun j => 𝓕⁻ (u j))
  rw [hG']
  apply Lp.ext
  filter_upwards [fourierInv_Lp_ae (delaySectorMomentum_integrable h₁) hG,
    flatTensor_ae (fun j => 𝓕⁻ (u j)) hLeg] with p hp hq
  exact hp.trans ((delaySectorFourier_product f p).trans hq.symm)

private def flatCoordinate {n : ℕ} (σ : Spins n) : PositionSector n →L[ℂ] FlatLp n :=
  (positionFlatten n).toContinuousLinearMap.comp
    ((PiLp.proj 2 (fun _ : Spins n => ℂ) (𝕜 := ℂ) σ).compLpL 2 volume)

private theorem flatCoordinate_ae {n : ℕ} (σ : Spins n) (u : PositionSector n) :
    flatCoordinate σ u =ᵐ[volume] fun p => sectorRep u (toShell p) σ := by
  exact (Lp.coeFn_compMeasurePreserving _ (toShell_preserving n)).trans
    ((toShell_preserving n).quasiMeasurePreserving.ae
      ((PiLp.proj 2 (fun _ : Spins n => ℂ) (𝕜 := ℂ) σ).coeFn_compLpL u))

private theorem marker_normalization {q : ℝ} (hq : 0 < q) :
    halfDensity (Position 3) q⁻¹ * (q ^ (3 / 2 : ℝ)) ^ 3 = 1 := by
  have hDim : Module.finrank ℝ (Position 3) = 9 := by
    simp [Position, QG.ScalarModel.Axis, finrank_euclideanSpace, Fintype.card_prod]
  have hPow : (q ^ (3 / 2 : ℝ)) ^ 3 = Real.sqrt (q ^ 9) := by
    rw [← Real.rpow_mul_natCast hq.le, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast_mul hq.le]
    norm_num
  rw [halfDensity, hDim, hPow, ← Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hq.le) _),
    ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, Real.sqrt_one]

private theorem oneDateMarkerChart_word {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : Spins 3)
    (w : Fin 3 → QG.Scalar.Binding.PressureFillingOneParticle.screened) :
    let q := ℓ / (2 * Real.pi)
    let hq : 0 < q := by positivity
    dilationMap (H := complexSpace) (inv_pos.mpr hq)
      (flatCoordinate σ (oneDatePhysicalWord hℓ w)) =
      flatTensor (fun j => 𝓕 (((w j).val (σ j)) : LegLp)) := by
  intro q hq
  let v : FlatLp 3 := flatCoordinate σ (oneDatePhysicalWord hℓ w)
  let f (j : Fin 3) : LegLp := 𝓕 (((w j).val (σ j)) : LegLp)
  have hRep : v =ᵐ[volume] fun p => productSector (physicalSource ℓ ∘ w) (toShell p) σ :=
    (flatCoordinate_ae σ (oneDatePhysicalWord hℓ w)).trans
      ((toShell_preserving 3).quasiMeasurePreserving.ae
        ((oneDateOrderedWord_rep _ _).mono fun _ hk => congrFun hk σ))
  apply Lp.ext
  filter_upwards [dilate_ae (H := complexSpace) (inv_pos.mpr hq) v,
    (Measure.quasiMeasurePreserving_smul (volume : Measure (Position 3))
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
  have hNorm : halfDensity (Position 3) q⁻¹ * ((ℓ / (2 * Real.pi)) ^ (3 / 2 : ℝ)) ^ 3 = 1 :=
    marker_normalization hq
  rw [hNorm, Complex.ofReal_one, one_mul]
  rfl

/-- The three-particle chart agrees with the inverse Fourier isometry
on every spin coordinate of the original closed momentum sector. -/
theorem oneDateMarker_chart_fourier {ℓ : ℝ} (hℓ : 0 < ℓ) (σ : Spins 3)
    {u : PositionSector 3} (hu : u ∈ momentumClosure hℓ 3) :
    let q := ℓ / (2 * Real.pi)
    let hq : 0 < q := by positivity
    flatCoordinate σ (chart hℓ 3 u) =
      𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq) (flatCoordinate σ u)) := by
  intro q hq
  let F := (flatCoordinate σ).comp (chart hℓ 3)
  let G := (Lp.fourierTransformₗᵢ (Position 3) ℂ).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((dilationMap (H := complexSpace) (inv_pos.mpr hq)).toContinuousLinearMap.comp (flatCoordinate σ))
  refine oneDateOnMomentumClosure hℓ F G (fun w => ?_) hu
  change flatCoordinate σ (chart hℓ 3 (oneDatePhysicalWord hℓ w)) =
    𝓕⁻ (dilationMap (H := complexSpace) (inv_pos.mpr hq) (flatCoordinate σ (oneDatePhysicalWord hℓ w)))
  rw [oneDateMarkerChart_word, flatTensor_fourierInv, chart_word hℓ]
  simp only [FourierTransform.fourierInv_fourier_eq]
  change flatCoordinate σ (oneDateSpatialWord w) = flatTensor (fun j => (w j).val (σ j))
  apply Lp.ext
  have hRep := (flatCoordinate_ae σ (oneDateSpatialWord w)).trans
    ((toShell_preserving 3).quasiMeasurePreserving.ae
      ((oneDateOrderedWord_rep _ _).mono fun _ hk => congrFun hk σ))
  exact hRep.trans (flatTensor_ae _ (fun _ => EventuallyEq.rfl)).symm

end QG.Scalar.Laboratory
