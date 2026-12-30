import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotationFrame
import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation
import QG.Scalar.Scattering.Reserves.PhysicalAxialAction

/-! The canonical Schwartz-label rotation agrees with the physical Fock
rotation of the energy data and preserves the strong energy norm. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.FittedStationaryRotation
open ScalarModel Boson QG.Geometry QG.Scalar.Binding QG.Scalar.Records
open BindingInternalRotation (spatial)
open BindingSourceRotation (spinEntry transformAmp_rest)
open FittedEinsteinShearRotation
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private axisRotation_point transform_axis_rotation tensor_fourier_rotation
  from QG.Scalar.BlackHoles.Records.Outgoing.EntranceAxialFourierRotation

private theorem fourierSlice_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) (v w : Slice)
    (hT : ∀ i j x, w.1.val i j x =
      (axisRotation U).mat (Matrix.of fun r s => v.1.val r s (U.symm x)) i j)
    (hS : ∀ x, w.2 x = v.2 (U.symm x)) (k : Space3) (a : Component) :
    fourierSlice w (U k) a = ∑ b, spinEntry U a b * fourierSlice v k b := by
  rcases a with ⟨i, j⟩ | ⟨⟩
  · change transform (w.1.val i j) (U k) = _
    rw [show (w.1.val i j : Space3 → ℝ) = _ from funext (hT i j)]
    have hH (r s : Axis) : Integrable (fun x => (Matrix.of fun a b => v.1.val a b x) r s) :=
      (v.1.val r s).integrable
    rw [tensor_fourier_rotation U _ hH]
    simp [Fintype.sum_sum_type, Fintype.sum_prod_type, spinEntry, fourierSlice,
      SpatialSimilarity.R, axisRotation, Matrix.of_apply, Complex.ofReal_mul]
  · change transform w.2 (U k) = _
    rw [show (w.2 : Space3 → ℝ) = (v.2 : Space3 → ℝ) ∘ U.symm from funext hS,
      transform_axis_rotation]
    simp [Fintype.sum_sum_type, spinEntry, fourierSlice]

private theorem amplitude_rotate (U : Space3 ≃ₗᵢ[ℝ] Space3) (h : ℝ) (z : Label)
    (k : Space3) (a : Component) :
    amplitude h ((axisRotation U).act z) (U k) a =
      ∑ b, spinEntry U a b * amplitude h z k b := by
  let T := axisRotation U
  have hf := T.fields_act z
  have hQ (i j : Axis) (x : Space3) : (T.act z).1.1.val i j x =
      T.mat (Matrix.of fun r s => z.1.1.val r s (U.symm x)) i j := by
    have hh := congrArg (fun f : Fields => f.q i j x) hf
    simpa only [fields, SpatialSimilarity.data, T, axisRotation_point] using hh
  have hφ (x : Space3) : (T.act z).1.2 x = z.1.2 (U.symm x) := by
    have hh := congrArg (fun f : Fields => f.phi x) hf
    simpa only [fields, SpatialSimilarity.data, Function.comp_apply, T, axisRotation_point] using hh
  have hP (i j : Axis) (x : Space3) : (T.act z).2.1.val i j x =
      T.mat (Matrix.of fun r s => z.2.1.val r s (U.symm x)) i j := by
    have hh := congrArg (fun f : Fields => f.p i j x) hf
    have hL : T.length = 1 := rfl
    simpa only [fields, SpatialSimilarity.data, hL, inv_one, one_mul, T, axisRotation_point] using hh
  have hπ (x : Space3) : (T.act z).2.2 x = z.2.2 (U.symm x) := by
    have hh := congrArg (fun f : Fields => f.pi x) hf
    have hL : T.length = 1 := rfl
    simpa only [fields, SpatialSimilarity.data, hL, inv_one, one_mul, T, axisRotation_point] using hh
  change amplitude h (T.act z) (U k) a = _
  simp only [amplitude, U.norm_map,
    fourierSlice_rotate U z.1 (T.act z).1 hQ hφ,
    fourierSlice_rotate U z.2 (T.act z).2 hP hπ,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- Axial rotation of the real label induces the same physical amplitude
as the Fock transformation, with Lebesgue almost-everywhere equality. -/
theorem energyData_rotate (c : Constants) (g : VacancySO3) (z : Label) :
    energyData c ((axisRotation (spatial g)).act z) =ᵐ[volume]
      transformAmp (physicalRotationLorentz g) (energyData c z) := by
  let U := spatial g
  let A := physicalRotationLorentz g
  let hA := physicalRotationLorentz_rest g
  have hR : (vacancyLorentzRotation A hA).val = U := physicalRotationLorentz_spatial g
  filter_upwards [U.symm.measurePreserving.quasiMeasurePreserving.ae (energyData_amplitude c z).2,
    Measure.ae_ne (volume : Measure Space3) 0] with k hs hk
  funext a
  have hs' : Screen ((vacancyLorentzRotation A hA).val.symm k)
      (energyData c z ((vacancyLorentzRotation A hA).val.symm k)) := by
    simpa only [hR] using hs
  change energyData c ((axisRotation U).act z) k a = transformAmp A (energyData c z) k a
  rw [transformAmp_rest A hA _ hk hs' a, hR]
  have hq := amplitude_rotate U c.hbar z (U.symm k) a
  rw [U.apply_symm_apply] at hq
  simp only [energyData, toEnergy, weightedAmp, Pi.smul_apply, Complex.real_smul,
    hq, U.symm.norm_map, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rotatedWeight (g : VacancySO3) (m : ℕ) (y : Amp) :
    xWeight m (transformAmp (physicalRotationLorentz g) y) =
      transformAmp (physicalRotationLorentz g) (xWeight m y) :=
  rotation_weight _ (physicalRotationLorentz_rest g) _ (fun k => by simp [ScalarModel.bracket]) y

theorem rotated_X (g : VacancySO3) {m : ℕ} {y : Amp} (hy : X m y) :
    X m (transformAmp (physicalRotationLorentz g) y) := by
  unfold X
  rw [rotatedWeight]
  exact transform_valid _ hy

theorem rotated_xNorm (g : VacancySO3) {m : ℕ} {y : Amp} (hy : X m y) :
    xNorm m (transformAmp (physicalRotationLorentz g) y) = xNorm m y := by
  simp only [xNorm, rotatedWeight, normAmp, transform_pair _ hy hy]

end QG.Scalar.Scattering.FittedStationaryRotation
