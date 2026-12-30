import QG.Scalar.Geometry.Radial.Evolution.RadialConformalSpectrum
import QG.Scalar.Geometry.Radial.Evolution.RadialSelectedShiftSpectrum

/-! Apply the weighted screen bound to the actual angular spectra. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Convolution ENNReal

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Scalar.Fields QG.Boson.TensorTests

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

namespace SelectedScalarDirection

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {A : Canonical.BH.Continuation g J} {K : Set ℝ}

/-- Frequency-side derivative of the exact normalized product, followed
by the angular flat tensor screen. -/
def screenedStrainSpectrum (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ) (b : Component)
    (i : Axis) : Space3 → ℂ :=
  derivWeight i fun k => radialMeshFibreProjection k
    (fun a => radialAngularProductSpectrum d (fun l => radialNativeShiftStrain Y l a) k) b

/-- On the selected tangent the nonconstant product costs order six in the
input direction, uniformly in the spatial entries and compact dates.
The measure for the weighted spectral norm is angular Lebesgue measure. -/
theorem tangent_screened_strain_spectrum_priced (hK : IsCompact K) (hC : 0 ≤ C) :
    ∃ B ≥ (0 : ℝ), ∀ r : SelectedScalarDirection A K C,
      ∃ (d : Space3 → ℂ) (Y : Space3 → Axis → ℂ),
        Measurable d ∧ Integrable d ∧ Integrable (fun k => ‖k‖ * ‖d k‖) ∧
        (A.a r.t).1.1 = inverseReal d ∧
        (∀ j, Measurable (fun k => Y k j)) ∧
        (∀ j l, ∃ H : SpatialLpJets 2 6 (r.tangentShiftStrain j l),
          (fun k => radialNativeShiftStrain Y k (tt j l)) =ᵐ[volume]
            slotFourier (r.tangentShiftStrain j l) H.value ∧
          r.tangentShiftStrain j l = inverseReal (fun k => radialNativeShiftStrain Y k (tt j l))) ∧
        ∀ b i, let F := fun k => (radialScreenWeight 6 k : ℂ) * screenedStrainSpectrum d Y b i k
          MemLp F 2 volume ∧ lpNorm F 2 volume ≤ B * r.weight := by
  obtain ⟨D, hD, hCoef⟩ := radial_conformal_spectrum_on_compact A hK 6
  obtain ⟨G, hG, hStrain⟩ :=
    tangent_shift_spectrum_priced (A := A) (K := K) hK hC
  obtain ⟨S, hS, hScreen⟩ := radial_screen_native_shift_output_weighted_L2
  let B : ℝ := ‖(radialAngularFactor : ℂ)‖ * (S.toReal * D * ((Fintype.card Component : ℝ) * G))
  refine ⟨B, by dsimp only [B]; positivity, fun r => ?_⟩
  obtain ⟨d, hd, hd₁, hMoment, hEq, hPrice, hPriceBound⟩ := hCoef r.t r.ht
  obtain ⟨Y, hY, hStrainEq, hInput⟩ := hStrain r
  refine ⟨d, Y, hd, hd₁, hMoment, hEq, fun j => (hY j).1, hStrainEq, fun b i => ?_⟩
  have hMeas (a : Component) : Measurable (fun k => radialNativeShiftStrain Y k a) := by
    rcases a with ⟨j,l⟩ | a
    · have hY' (j : Axis) : Measurable (fun k => Y k j) := (hY j).1
      simp only [radialNativeShiftStrain, Sum.elim_inl]
      fun_prop
    · simp [radialNativeShiftStrain]
  let p := fun q => (1 + ‖q‖ ^ 2) * (radialScreenWeight 6 q * (‖q‖ * ‖d q‖))
  let U := fun a k => (radialScreenWeight 6 k : ℂ) * radialNativeShiftStrain Y k a
  let H := fun k => (radialScreenWeight 6 k : ℂ) * ((Complex.I * (k i : ℂ)) *
    ∑ a, screenCoordinate a k b * ∫ q, d q * radialNativeShiftStrain Y (k - q) a)
  obtain ⟨hH, hBound⟩ := hScreen 6 d Y b i hd hMeas hPrice (fun a => (hInput a).1)
  have hPoint (k : Space3) : (radialScreenWeight 6 k : ℂ) *
      screenedStrainSpectrum d Y b i k = ((radialAngularFactor : ℂ) • H) k := by
    change (radialScreenWeight 6 k : ℂ) * ((k i : ℂ) * Complex.I *
      ∑ a, ((radialAngularFactor : ℂ) *
        (∫ q, d q * radialNativeShiftStrain Y (k - q) a)) * screenCoordinate a k b) =
      (radialAngularFactor : ℂ) * H k
    have hSumAt : (∑ a, ((radialAngularFactor : ℂ) *
        (∫ q, d q * radialNativeShiftStrain Y (k - q) a)) * screenCoordinate a k b) =
        (radialAngularFactor : ℂ) *
          ∑ a, screenCoordinate a k b * ∫ q, d q * radialNativeShiftStrain Y (k - q) a := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [hSumAt]
    dsimp only [H]
    ring
  change MemLp (fun k => (radialScreenWeight 6 k : ℂ) * screenedStrainSpectrum d Y b i k) 2 volume ∧
    lpNorm (fun k => (radialScreenWeight 6 k : ℂ) * screenedStrainSpectrum d Y b i k) 2 volume ≤ _
  rw [funext hPoint]
  refine ⟨hH.const_smul _, ?_⟩
  have hFin : S * eLpNorm p 2 volume * (∑ a, eLpNorm (U a) 2 volume) ≠ ∞ := by
    apply (ENNReal.mul_lt_top (ENNReal.mul_lt_top hS hPrice.eLpNorm_lt_top) _).ne
    exact ENNReal.sum_lt_top.mpr fun a _ => (hInput a).1.eLpNorm_lt_top
  have hReal : lpNorm H 2 volume ≤ S.toReal * lpNorm p 2 volume * (∑ a, lpNorm (U a) 2 volume) := by
    change eLpNorm H 2 volume ≤
      S * eLpNorm p 2 volume * (∑ a, eLpNorm (U a) 2 volume) at hBound
    have h := ENNReal.toReal_mono hFin hBound
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sum (fun a _ => (hInput a).1.eLpNorm_ne_top)] at h
    simpa only [toReal_eLpNorm] using h
  have hSum : (∑ a, lpNorm (U a) 2 volume) ≤ (Fintype.card Component : ℝ) * (G * r.weight) := by
    calc
      _ ≤ ∑ _ : Component, G * r.weight := Finset.sum_le_sum fun a _ => (hInput a).2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [lpNorm_const_smul, coe_nnnorm]
  calc
    _ ≤ ‖(radialAngularFactor : ℂ)‖ * (S.toReal * D *
        ((Fintype.card Component : ℝ) * (G * r.weight))) := by
      apply mul_le_mul_of_nonneg_left (hReal.trans ?_) (norm_nonneg _)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hPriceBound ENNReal.toReal_nonneg)
        hSum (Finset.sum_nonneg fun a _ => lpNorm_nonneg)
          (mul_nonneg ENNReal.toReal_nonneg hD)
    _ = B * r.weight := by dsimp only [B]; ring

end SelectedScalarDirection

end QG.Scalar.Geometry.Dirichlet
