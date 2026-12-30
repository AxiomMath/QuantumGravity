import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasQuantitativeNative
import QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice
import QG.Scalar.Geometry.CalibrationNative.NativeCoefficientPlacedCover

/-! Quantitative mesh and placement bounds for the scheduled native symbol. -/

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAntiWickCoherent NativeAperture
  NativeCoefficientPlacedCover NativeMeshInputSymbol

open private ampLp_sum from QG.Scalar.Geometry.CalibrationNative.NativeCoherentPlane
open private mesh_orthonormal from QG.Scalar.Geometry.CalibrationNative.NativeMeshLabelPrice
open private amplitude_translated scalar_L2_eq_dist normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement

variable {s : Schedule} {j : ℕ}

private theorem scheduled_amplitude_norm (S : Stage s j) (p : Coeff S) :
    normAmp (amplitude S p) = ‖(WithLp.toLp 2 p : MeshSpace S.modes)‖ := by
  have hp := amplitude_valid S p
  rw [← ampLp_norm hp]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [EuclideanSpace.norm_sq_eq, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hS : ampLp (amplitude S p) = ∑ i, p i • ampLp (S.modes.b i) := by
    unfold NativeAperture.amplitude
    rw [ampLp_sum _ _ (fun i => amplitude_smul _ (S.modes.valid i))]
    simp_rw [ampLp_smul _ (S.modes.valid _)]
  rw [hS, (mesh_orthonormal S.modes).inner_sum]
  simp only [RCLike.re_eq_complex_re, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.sq_norm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

private theorem scheduled_label_synthesis (S : Stage s j) (w : MeshSpace S.modes) :
    label S.modes (amplitude S (WithLp.ofLp w)) = w := by
  ext i
  change pairAmp (S.modes.b i) (amplitude S (WithLp.ofLp w)) = WithLp.ofLp w i
  rw [NativeAperture.amplitude, DifferenceProof.pairSumRight _
    (fun l _ => amplitude_smul _ (S.modes.valid l)) (S.modes.valid i)]
  simp [pair_smul_right, S.modes.ortho]

/-- The amplitude of an installed projected label contracts its
Euclidean mesh norm, using the installed stage norm control. -/
theorem regularHeatScheduled_projected_amplitude_le (S : Stage s j) (w : MeshSpace S.modes) :
    normAmp (amplitude S (projectCoefficients S w)) ≤ ‖w‖ := by
  let p := projectCoefficients S w
  have hProject : amplitude S p = S.project (amplitude S (WithLp.ofLp w)) := by
    change amplitude S p = amplitude S
      (projectCoefficients S (label S.modes (amplitude S (WithLp.ofLp w))))
    rw [scheduled_label_synthesis]
  calc
    normAmp (amplitude S p) ≤ normAmp (amplitude S (WithLp.ofLp w)) := by
      rw [hProject]
      exact S.normControl _ (amplitude_valid S _)
    _ = ‖w‖ := scheduled_amplitude_norm S (WithLp.ofLp w)

/-- The installed projection has norm at most one from the Euclidean
Gaussian mesh into the projected coefficient space with its sup norm. -/
theorem regularHeatMeshProjection_norm_le_one (S : Stage s j) :
    ‖regularHeatMeshProjection S‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro w
  rw [one_mul, regularHeatMeshProjection_apply]
  let p := projectCoefficients S w
  calc
    ‖p‖ ≤ ‖(WithLp.toLp 2 p : MeshSpace S.modes)‖ := by
      have hPi : ∀ i, ‖p i‖ ≤ ‖(WithLp.toLp 2 p : MeshSpace S.modes)‖ :=
        fun i => PiLp.norm_apply_le (WithLp.toLp 2 p : MeshSpace S.modes) i
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hPi
    _ = normAmp (amplitude S p) := (scheduled_amplitude_norm S p).symm
    _ ≤ ‖w‖ := regularHeatScheduled_projected_amplitude_le S w

private theorem scheduled_amplitude_norm_le (S : Stage s j) (p : Coeff S) :
    normAmp (amplitude S p) ≤ (S.modes.d : ℝ) * ‖p‖ := by
  rw [scheduled_amplitude_norm]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin S.modes.d, ‖p‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm p i) 2)
    _ = (S.modes.d : ℝ) * ‖p‖ ^ 2 := by simp
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show S.modes.d ≤ S.modes.d ^ 2 by
        nlinarith [Nat.zero_le S.modes.d])) (sq_nonneg _)

/-- A strict Fourier placement margin gives an explicit collar in the
original coefficient sup norm. It works for a union of placed charts
even when the reference translation and date depend on the centre. -/
theorem regularHeatScheduled_thickening_placed (S : Stage s j)
    {Y : Set Amp} (hY : ∀ y ∈ Y, Amplitude y) {V : Set (Coeff S)}
    {H η ρ a : ℝ} (hMargin : η + (4 * a) * (S.modes.d : ℝ) ≤ ρ)
    (hPlaced : ∀ p ∈ V, ∃ y ∈ Y, p ∈ placedCoefficients S y H η) :
    thickening (4 * a) V ⊆ ⋃ y ∈ Y, placedCoefficients S y H ρ := by
  intro p hp
  rw [thickening_eq_biUnion_ball] at hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hp
  obtain ⟨y, hy, x, hx, hNear⟩ := hPlaced q hq
  apply mem_iUnion₂.mpr
  refine ⟨y, hy, x, hx, ?_⟩
  have hqA := amplitude_valid S q
  have hpA := amplitude_valid S p
  have hyA := amplitude_translated (hY y hy) x
  rw [← scalar_L2_eq_dist hpA hyA]
  rw [← scalar_L2_eq_dist hqA hyA] at hNear
  have hDist :
      dist (ampLp (scalar (amplitude S p))) (ampLp (scalar (amplitude S q))) ≤
        (S.modes.d : ℝ) * dist p q := by
    rw [scalar_L2_eq_dist hpA hqA, dist_eq_norm]
    change lpNorm (fun k => (amplitude S p - amplitude S q) k sc) 2 volume ≤ _
    rw [← normAmp_scalar_eq_lpNorm (amplitude_sub hpA hqA)]
    apply (normAmp_scalar_part_le (amplitude_sub hpA hqA)).trans
    rw [show amplitude S p - amplitude S q = amplitude S (p - q) by
      simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]]
    exact scheduled_amplitude_norm_le S (p - q)
  have hδ := mul_le_mul_of_nonneg_left (mem_ball.mp hpq).le (Nat.cast_nonneg (S.modes.d))
  have hTriangle := dist_triangle (ampLp (scalar (amplitude S p)))
    (ampLp (scalar (amplitude S q))) (ampLp (scalar (DS.translate x y)))
  refine hTriangle.trans_lt ((add_lt_add_of_le_of_lt (hDist.trans hδ) hNear).trans_le ?_)
  linarith only [hMargin]

/-- The multiplier's Fourier L² cap on the projected collar follows
from the cap of the labels, with the stated enlargement for the
coefficient sup-norm neighborhood. -/
theorem regularHeatScheduled_projected_collar_norm (S : Stage s j)
    {U : Set (MeshSpace S.modes)} {Q a : ℝ} (hU : ∀ w ∈ U, ‖w‖ ≤ Q) :
    ∀ p ∈ thickening (4 * a) (closure (projectCoefficients S '' U)),
      normAmp (amplitude S p) ≤ Q + (4 * a) * (S.modes.d : ℝ) := by
  have hCont : Continuous (fun p : Coeff S => normAmp (amplitude S p)) := by
    simp_rw [scheduled_amplitude_norm S]
    exact ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin S.modes.d => ℂ)).symm.continuous).norm
  have hClosure : closure (projectCoefficients S '' U) ⊆
      {p | normAmp (amplitude S p) ≤ Q} := by
    apply closure_minimal _ (isClosed_Iic.preimage hCont)
    rintro _ ⟨w, hw, rfl⟩
    exact (regularHeatScheduled_projected_amplitude_le S w).trans (hU w hw)
  intro p hp
  rw [thickening_eq_biUnion_ball] at hp
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.mp hp
  have hQ : normAmp (amplitude S q) ≤ Q := hClosure hq
  have hAdd : amplitude S p = amplitude S (p - q) + amplitude S q := by
    rw [show amplitude S (p - q) = amplitude S p - amplitude S q by
      simp only [NativeAperture.amplitude, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]]
    exact (sub_add_cancel _ _).symm
  have hδ : ‖p - q‖ ≤ 4 * a := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hpq).le
  calc
    normAmp (amplitude S p) ≤ normAmp (amplitude S (p - q)) + normAmp (amplitude S q) := by
      rw [hAdd, ← ampLp_norm (amplitude_valid S (p - q)), ← ampLp_norm (amplitude_valid S q),
        ← ampLp_norm (amplitude_add (amplitude_valid S (p - q)) (amplitude_valid S q)),
        ampLp_add (amplitude_valid S (p - q)) (amplitude_valid S q)]
      exact norm_add_le _ _
    _ ≤ _ := by
      calc
        _ ≤ (S.modes.d : ℝ) * ‖p - q‖ + Q := add_le_add (scheduled_amplitude_norm_le S _) hQ
        _ ≤ (S.modes.d : ℝ) * (4 * a) + Q :=
          add_le_add (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)) le_rfl
        _ = _ := by ring

end QG.Scalar.Fields
