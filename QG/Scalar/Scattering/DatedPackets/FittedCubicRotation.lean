import QG.Scalar.Scattering.DatedPackets.FittedCubicJetRotation
import QG.Scalar.Scattering.UpperClock.Energy.FittedEinsteinShearRotation
import QG.Geometry.Constraints.SpatialSimilarity

/-! Physical rotation of the three plane waves in the inverse shear.
The two crossed Einstein traces use the jet of the full density, so the
spatial divergence terms are retained. -/

noncomputable section
open Matrix
namespace QG.Scalar.Scattering
open ScalarModel Boson QG.Scalar.Binding BindingSourceRotation

namespace CubicRotation
open private spatialMatrix spatialMatrix_coord from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceRotation
open private phaseDirection legJet from QG.Boson.Symbol.PlaneJet

private def spatial (R : Space3 ≃ₗᵢ[ℝ] Space3) : CubicRotation where
  R := spatialMatrix R
  ortho := by
    let U : QG.Geometry.SpatialSimilarity := ⟨R,1,one_pos,0⟩
    ext i j
    have h := congrArg (fun M : Mat3 => (M i j : ℂ)) U.ortho
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U,
      QG.Geometry.SpatialSimilarity.R, spatialMatrix, Matrix.of_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero] using h

private theorem outer (R : Space3 ≃ₗᵢ[ℝ] Space3) (u v : Space3) :
    (spatial R).mat (Matrix.of fun i j => ((u i * v j : ℝ) : ℂ)) =
      Matrix.of fun i j => ((R u i * R v j : ℝ) : ℂ) := by
  ext i j
  rw [matrix_entries]
  simp only [Matrix.of_apply, Complex.ofReal_mul, ← spatialMatrix_coord R u,
    ← spatialMatrix_coord R v, Finset.sum_mul, Finset.mul_sum, spatial]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private theorem phase (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (r : ℝ) (i : Axis) :
    (∑ a, (spatial R).R i a * (phaseDirection k a / r)) = phaseDirection (R k) i / r := by
  simp only [phaseDirection, ← spatialMatrix_coord R k, Finset.mul_sum, Finset.sum_div, spatial]
  exact Finset.sum_congr rfl fun a _ => by ring

private theorem first_phase (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (r : ℝ)
    (M : MetricMatrix) :
    (spatial R).first (fun d => (phaseDirection k d / r) • M) =
      fun d => (phaseDirection (R k) d / r) • (spatial R).mat M := by
  funext d
  rw [first_apply]
  simp only [mat_smul, smul_smul, ← Finset.sum_smul, phase]

private theorem second_phase (R : Space3 ≃ₗᵢ[ℝ] Space3) (k : Space3) (r : ℝ)
    (M : MetricMatrix) :
    (spatial R).second (fun e d => ((phaseDirection k e / r) * (phaseDirection k d / r)) • M) =
      fun e d => ((phaseDirection (R k) e / r) * (phaseDirection (R k) d / r)) • (spatial R).mat M := by
  funext e
  rw [second_apply]
  have he (a : Axis) :
      (fun d => ((phaseDirection k a / r) * (phaseDirection k d / r)) • M) =
        (phaseDirection k a / r) • (fun d => (phaseDirection k d / r) • M) := by
    funext d
    rw [Pi.smul_apply, smul_smul]
  simp_rw [he, map_smul, first_phase, smul_smul, ← Finset.sum_smul, phase]
  funext d
  rw [Pi.smul_apply, smul_smul]

variable {A : Lorentz} (hA : A.L (1,0) = (1,0)) {v : Amp} {k : Shell 3}
private abbrev spatialIso (A : Lorentz) (hA : A.L (1, 0) = (1, 0)) :
    Space3 ≃ₗᵢ[ℝ] Space3 :=
  (vacancyLorentzRotation A hA).val

local notation "ρ" => spatialIso A hA

private theorem spin {q : Space3} (hq : q ≠ 0) (hv : Screen q (v q)) :
    tensorEntries (transformAmp A v (ρ q)) = (spatial ρ).mat (tensorEntries (v q)) ∧
      transformAmp A v (ρ q) sc = v q sc := by
  have hs : Screen ((ρ).symm (ρ q)) (v ((ρ).symm (ρ q))) := by simpa only [(ρ).symm_apply_apply] using hv
  have hn := (map_ne_zero_iff ρ (ρ).injective).mpr hq
  constructor
  · ext i j
    rw [matrix_entries]
    simp only [tensorEntries, Matrix.of_apply, transformAmp_rest A hA v hn hs, (ρ).symm_apply_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, spinEntry, tt, zero_mul, Finset.sum_const_zero, add_zero]
    rfl
  · simp [transformAmp_rest A hA v hn hs, Fintype.sum_sum_type, spinEntry, sc]

private theorem leg (r : ℝ) {q : Space3} (hq : q ≠ 0) (hv : Screen q (v q)) :
    normalizedLeg r (ρ q) (transformAmp A v (ρ q)) = (spatial ρ).jet (normalizedLeg r q (v q)) := by
  simp only [normalizedLeg_apply, legJet, jet, LinearMap.coe_mk, AddHom.coe_mk, (spin hA hq hv).1,
    first_phase, second_phase, (ρ).norm_map, mat_smul]

private theorem tensor (hk : ∀ i, k i ≠ 0) (hv : ∀ i, Screen (k i) (v (k i))) (s : Finset (Fin 3)) :
    let l : Shell 3 := fun i => ρ (k i)
    let w := transformAmp A v
    tensorCubic (weightedWaves s (fun i => legWeight (l i)) w l)
      (weightedWaves s (fun _ => 1) w l) =
      tensorCubic (weightedWaves s (fun i => legWeight (k i)) v k)
        (weightedWaves s (fun _ => 1) v k) := by
  intro l w
  have hl (i : Fin 3) : l i ≠ 0 := (map_ne_zero_iff ρ (ρ).injective).mpr (hk i)
  have hR : momentumRadius l = momentumRadius k := by simp only [l,momentumRadius,(ρ).norm_map]
  have he (i : Fin 3) : legWeight (l i) = legWeight (k i) := by simp only [l,legWeight,(ρ).norm_map]
  have hw (i : Fin 3) := leg hA (momentumRadius k) (hk i) (hv i)
  rw [tensorCubic_jet (Complex.ofReal_ne_zero.mpr (momentumRadius_pos hl).ne')
      (weightedWaves_analytic _ _ _ _) (fun d i j => weightedWaves_cd_analytic _ _ _ _ 0 d i j),
    tensorCubic_jet (Complex.ofReal_ne_zero.mpr (momentumRadius_pos hk).ne')
      (weightedWaves_analytic _ _ _ _) (fun d i j => weightedWaves_cd_analytic _ _ _ _ 0 d i j),
    normalizedCubicJet_waves s w hl, normalizedCubicJet_waves s v hk, hR]
  have hsum : (∑ i ∈ s, legWeight (l i) • normalizedLeg (momentumRadius k) (l i) (w (l i))) =
      (spatial ρ).jet (∑ i ∈ s, legWeight (k i) • normalizedLeg (momentumRadius k) (k i) (v (k i))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, he]; exact congrArg (_ • ·) (hw i)
  rw [hsum, cubic_differential]

/-- Rotation invariance at each triple of nonzero momenta on the screens.
The common-total restriction is only needed later in the polarized shear. -/
theorem cubicKernel_rest (c : Constants) (hk : ∀ i, k i ≠ 0)
    (hv : ∀ i, Screen (k i) (v (k i))) :
    cubicKernel c (transformAmp A v) (fun i => ρ (k i)) = cubicKernel c v k := by
  have hB := (spatial ρ).mat_dot (tensorEntries (v (k 0)))
    (Matrix.of fun i j => ((k 1 i * k 2 j : ℝ) : ℂ))
  rw [outer, ← (spin hA (hk 0) (hv 0)).1] at hB
  have hA' (s : Finset (Fin 3)) (v : Amp) (k : Shell 3) :
      (∑ i ∈ s, waveTensor v (k i)) = weightedWaves s (fun _ => 1) v k := by
    simp [weightedWaves]
  have hQ (s : Finset (Fin 3)) (v : Amp) (k : Shell 3) :
      (∑ i ∈ s, (-Complex.I / ‖k i‖) • waveTensor v (k i)) =
        weightedWaves s (fun i => legWeight (k i)) v k := rfl
  simp only [tensorEntries, Matrix.of_apply] at hB
  let l : Shell 3 := fun i => ρ (k i)
  let w := transformAmp A v
  have hTensor (s : Finset (Fin 3)) :
      tensorCubic (∑ i ∈ s, (-Complex.I / ‖l i‖) • waveTensor w (l i))
          (∑ i ∈ s, waveTensor w (l i)) =
        tensorCubic (∑ i ∈ s, (-Complex.I / ‖k i‖) • waveTensor v (k i))
          (∑ i ∈ s, waveTensor v (k i)) := by
    rw [hQ s w l, hA' s w l, hQ s v k, hA' s v k]
    exact tensor hA hk hv s
  change cubicKernel c w l = _
  simp only [cubicKernel, hTensor, l, w]
  simp only [hB, (spin hA (hk 1) (hv 1)).2, (spin hA (hk 2) (hv 2)).2, (ρ).norm_map]

end CubicRotation

/-- The full geometric cubic gives the Fourier input to the actual
strong Riesz transform of the selected Einstein trial. -/
theorem fittedEinsteinCubicRotation (c : Constants) (g : VacancySO3) :
    FittedEinsteinShearRotation.CubicRotation (physicalRotationLorentz_rest g) c :=
  fun _ _ hk _ hv => CubicRotation.cubicKernel_rest (physicalRotationLorentz_rest g) c hk hv

end QG.Scalar.Scattering
