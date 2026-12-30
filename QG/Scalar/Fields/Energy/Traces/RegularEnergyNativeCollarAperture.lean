import QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarExtension
import QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost

/-! Bounds for the original annular probe multiplier and normalizer in energy coordinates. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAperture NativeStageDifferentiation QG.Scalar.Geometry.Dirichlet
open ScalarModel.BH (Schedule units)
open private probe_pair_toEnergy from QG.Scalar.Geometry.Radial.Mesh.RadialActivationFractionCost
open private amplitude_translated normAmp_translate_exact normAmp_scalar_part_le
  from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private nativeCollar_weighted_amplitude from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarEnergy
open private nativeCollarPower_eq from QG.Scalar.Fields.Energy.Traces.RegularEnergyNativeCollarExtension

set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

def nativeCollarProbePrice (S : Stage s j) : ℝ :=
  ∑ i, normAmp (toAmp units (S.probe i))

theorem nativeCollarProbePrice_nonneg (S : Stage s j) :
    0 ≤ nativeCollarProbePrice S := by
  apply Finset.sum_nonneg
  intro i _
  unfold normAmp
  positivity

/-- Only the annular test, rather than the entirety of the mesh, carries
an inverse Fourier weight. The estimate is uniform in the translation. -/
theorem nativeCollar_probe_read_norm (S : Stage s j) (x : Space3) :
    ‖nativeCollarProbeRead S x‖ ≤ nativeCollarProbePrice S := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (nativeCollarProbePrice_nonneg S)
  intro p
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (nativeCollarProbePrice_nonneg S) (norm_nonneg _))).mpr
  intro i
  let z := amplitude S (nativeCollarDecode S p)
  have hz : Amplitude (toEnergy units z) := nativeCollar_weighted_amplitude S _
  have hEq : toEnergy units (scalar z) = scalar (toEnergy units z) := by
    funext k c
    cases c <;> simp [scalar, toEnergy, weightedAmp]
  have hScalar : Amplitude (toEnergy units (scalar z)) := hEq.symm ▸ amplitude_scalar_part hz
  have hNorm : normAmp (toEnergy units z) = ‖p‖ := by
    rw [← xNorm_zero_eq_normAmp, ← nativeCollarEnergyCoordinates_norm]
    exact congrArg norm ((nativeCollarEnergyCoordinates S).apply_symm_apply p)
  rw [nativeCollarProbeRead_apply, probe_pair_toEnergy]
  change ‖pairAmp (toAmp units (S.probe i)) (DS.translate x (toEnergy units (scalar z)))‖ ≤ _
  rw [hEq]
  have h := pair_bound (annular_toAmp (c := units) (S.probes i).1) (amplitude_translated hScalar x)
  rw [normAmp_translate_exact, hEq] at h
  refine h.trans (mul_le_mul ?_ ((normAmp_scalar_part_le hz).trans_eq hNorm)
    (by unfold normAmp; positivity) (nativeCollarProbePrice_nonneg S))
  exact Finset.single_le_sum (f := fun l => normAmp (toAmp units (S.probe l)))
    (fun l _ => Real.sqrt_nonneg _) (Finset.mem_univ i)

def nativeCollarProbePower {d : ℕ} (u : Fin d → ℂ) : ℝ := ∑ i, ‖u i‖ ^ 2

private theorem nativeCollarProbePower_contDiff (d : ℕ) (n : ℕ) :
    ContDiff ℝ n (nativeCollarProbePower (d := d)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ

/-- Derivative bound for the aperture using a common support ball and the
original cutoff profile on the annular features. Both bounds can be
chosen from the finite bank ahead of the schedule. -/
theorem nativeCollar_aperture_derivative (S : Stage s j)
    {U : Set (NativeCollarEnergySpace S)} (hU : IsOpen U)
    {R : ℝ} (hSupport : ∀ p ∈ U,
      Function.support (weight S.probe S.cutoff (amplitude S (nativeCollarDecode S p))) ⊆
        closedBall (0 : Space3) R) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hCutoff : ∀ u : Fin S.count → ℂ,
      ‖iteratedFDeriv ℝ n (S.cutoff ∘ nativeCollarProbePower) u‖ ≤ C) :
    ∀ p ∈ U, ‖iteratedFDeriv ℝ n (aperture S ∘ nativeCollarDecode S) p‖ ≤
      (C * (nativeCollarProbePrice S) ^ n) * volume.real (closedBall (0 : Space3) R) := by
  intro p hp
  let F (w : NativeCollarEnergySpace S × Space3) := weightIntegrand S (nativeCollarDecode S w.1, w.2)
  have hF : ContDiff ℝ n F := (weight_contDiff S n).comp
    (((nativeCollarDecode S).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have hEq : aperture S ∘ nativeCollarDecode S =ᶠ[𝓝 p] compactIntegral (closedBall 0 R) F := by
    filter_upwards [hU.mem_nhds hp] with q hq
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => Function.notMem_support.mp fun h => hy (hSupport q hq h))
  rw [(hEq.iteratedFDeriv ℝ n).eq_of_nhds]
  apply regularHeatScheduled_compactIntegral_coeff_deriv_le (isCompact_closedBall _ _) hF p
  intro y _
  let L := nativeCollarProbeRead S y
  let G := S.cutoff ∘ (nativeCollarProbePower (d := S.count))
  have hG : ContDiff ℝ n G := (S.cutoffStep.2.1 n).comp (nativeCollarProbePower_contDiff _ _)
  have hRead : (fun q => F (q, y)) = G ∘ L := by
    funext q
    simp only [F, G, L, Function.comp_apply, nativeCollarProbePower, weightIntegrand, weight,
      probePower, nativeCollarProbeRead_apply]
  rw [hRead, L.iteratedFDeriv_comp_right hG p le_rfl]
  have hBound := (iteratedFDeriv ℝ n G (L p)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hBound
  exact hBound.trans (mul_le_mul (hCutoff _) (pow_le_pow_left₀ (norm_nonneg _) (nativeCollar_probe_read_norm S y) n)
    (by positivity) hC)

/-- The cutoff-divided-by-power profile is paid on a finite feature ball
whose radius uses the actual energy cap. -/
theorem nativeCollar_multiplier_derivative (S : Stage s j) {M : ℝ} (n : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hCutoff : ∀ u : Fin S.count → ℂ, ‖u‖ ≤ nativeCollarProbePrice S * M →
      ‖iteratedFDeriv ℝ n (fun v => S.cutoff (nativeCollarProbePower v) /
        (nativeCollarProbePower v) ^ 2) u‖ ≤ C) :
    ∀ p : NativeCollarEnergySpace S, ‖p‖ ≤ M →
      ‖iteratedFDeriv ℝ n (regularHeatNativeMultiplier S ∘ nativeCollarDecode S) p‖ ≤
        C * (nativeCollarProbePrice S) ^ n := by
  intro p hp
  let L := nativeCollarProbeRead S 0
  let G (u : Fin S.count → ℂ) := S.cutoff (nativeCollarProbePower u) / (nativeCollarProbePower u) ^ 2
  have hG : ContDiff ℝ n G :=
    (cutoff_div_sq_contDiff S n).comp (nativeCollarProbePower_contDiff _ _)
  have hEq : regularHeatNativeMultiplier S ∘ nativeCollarDecode S = G ∘ L := by
    funext q
    change S.cutoff (nativeCollarPower S q) / (nativeCollarPower S q) ^ 2 = G (L q)
    rw [nativeCollarPower_eq]
    rfl
  have hL := nativeCollar_probe_read_norm S 0
  have hB : ‖L p‖ ≤ nativeCollarProbePrice S * M :=
    (L.le_opNorm p).trans (mul_le_mul hL hp (norm_nonneg _) (nativeCollarProbePrice_nonneg S))
  rw [hEq, L.iteratedFDeriv_comp_right hG p le_rfl]
  have hBound := (iteratedFDeriv ℝ n G (L p)).norm_compContinuousLinearMap_le (fun _ => L)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hBound
  exact hBound.trans (mul_le_mul (hCutoff _ hB) (pow_le_pow_left₀ (norm_nonneg _) hL n)
    (by positivity) hC)

end QG.Scalar.Fields
