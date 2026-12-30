import QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry
import QG.Scalar.Geometry.Radial.Mesh.RadialNativeProbeInstall

/-! Fixed-probe derivative bounds for the installed native multiplier. -/

noncomputable section

open Function Metric Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.FractionSymbol
open QG.Scalar.Geometry NativeAperture NativeStageDifferentiation

open private pair_scalar from QG.Scalar.Geometry.CalibrationNative.NativeAperture
open private scheduled_amplitude_norm_le from QG.Scalar.Fields.Energy.Preparation.RegularEnergyPreparedScalarHeatBiasScheduledGeometry

variable {s : Schedule} {j n : ℕ}

private def scheduled_probe_map (S : Stage s j) (probe : Fin n → Amp) :
    Coeff S →L[ℝ] (Fin n → ℂ) :=
  ((Matrix.mulVecLin ((fun i k => pairAmp (probe i) (S.modes.b k)) :
    Matrix (Fin n) (Fin S.modes.d) ℂ)).restrictScalars ℝ).toContinuousLinearMap

private theorem scheduled_probe_map_apply (S : Stage s j) {probe : Fin n → Amp}
    (hp : ∀ i, Amplitude (probe i)) (p : Coeff S) (i : Fin n) :
    scheduled_probe_map S probe p i = pairAmp (probe i) (amplitude S p) := by
  rw [NativeAperture.amplitude, DifferenceProof.pairSumRight _
    (fun l _ => amplitude_smul _ (S.modes.valid l)) (hp i)]
  simp only [pair_smul_right]
  change (∑ l, pairAmp (probe i) (S.modes.b l) * p l) = _
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem scheduled_probe_map_pointwise (S : Stage s j) {probe : Fin n → Amp}
    (hp : ∀ i, Amplitude (probe i)) (p : Coeff S) :
    ‖scheduled_probe_map S probe p‖ ≤ (∑ i, normAmp (probe i)) * normAmp (amplitude S p) := by
  have hNorm {z : Amp} (hz : Amplitude z) : 0 ≤ normAmp z := by
    rw [← ampLp_norm hz]
    exact norm_nonneg _
  have hProbe : 0 ≤ ∑ i, normAmp (probe i) := Finset.sum_nonneg fun i _ => hNorm (hp i)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hProbe (hNorm (amplitude_valid S p)))).mpr
  intro i
  rw [scheduled_probe_map_apply S hp]
  exact (pair_bound (hp i) (amplitude_valid S p)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ => hNorm (hp i)) (Finset.mem_univ i))
      (hNorm (amplitude_valid S p)))

/-- On the ordinary Fourier L² ball of radius `X`, the native multiplier
with the installed common cutoff and fixed probes has a common derivative
profile. Each derivative in the original sup-norm coordinates pays at
most one mesh dimension factor and one fixed probe norm factor. -/
theorem regularHeatScheduled_multiplier_bounds (S : ∀ j, Stage s j) (probe : Fin n → Amp)
    {e X : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i)) :
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ j m (p : Coeff (stageWithNativeProbes (S j) (S 0) probe he hp)),
        normAmp (amplitude (stageWithNativeProbes (S j) (S 0) probe he hp) p) ≤ X →
        ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier
          (stageWithNativeProbes (S j) (S 0) probe he hp)) p‖ ≤
          C m * ((∑ i, normAmp (probe i)) * ((S j).modes.d : ℝ)) ^ m := by
  let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hp
  let P (u : Fin n → ℂ) := ∑ i, ‖u i‖ ^ 2
  let G (u : Fin n → ℂ) := (T 0).cutoff (P u) / (P u) ^ 2
  let K := ∑ i, normAmp (probe i)
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by
    rw [← ampLp_norm (hp i).1.1]
    exact norm_nonneg _
  have hG (m : ℕ) : ContDiff ℝ m G :=
    (cutoff_div_sq_contDiff (T 0) m).comp
      (ContDiff.sum fun i _ => (contDiff_apply ℝ ℂ i).norm_sq ℂ)
  have hC (m : ℕ) :
      ∃ C ≥ (0 : ℝ), ∀ u ∈ closedBall (0 : Fin n → ℂ) (K * X),
        ‖iteratedFDeriv ℝ m G u‖ ≤ C := by
    have hCont := (hG m).continuous_iteratedFDeriv le_rfl
    obtain ⟨C, hC⟩ := ((isCompact_closedBall _ _).image hCont.norm).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun u hu => ?_⟩
    exact (hC (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  choose C hC₀ hC using hC
  refine ⟨C, hC₀, ?_⟩
  intro j m p hAmp
  let A := scheduled_probe_map (T j) probe
  have hApt (p : Coeff (T j)) : ‖A p‖ ≤ K * normAmp (amplitude (T j) p) :=
    scheduled_probe_map_pointwise _ (fun i => (hp i).1.1) p
  have hA : ‖A‖ ≤ K * ((S j).modes.d : ℝ) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK (Nat.cast_nonneg _))
    exact fun q => (hApt q).trans
      ((mul_le_mul_of_nonneg_left (scheduled_amplitude_norm_le (T j) q) hK).trans_eq (mul_assoc ..).symm)
  have hEq : regularHeatNativeMultiplier (T j) = G ∘ A := by
    funext q
    change (T j).cutoff (probePower probe (amplitude (T j) q)) /
      (probePower probe (amplitude (T j) q)) ^ 2 = G (A q)
    have hPower : probePower probe (amplitude (T j) q) = P (A q) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show A q i = _ from scheduled_probe_map_apply _ (fun i => (hp i).1.1) q i,
        pair_scalar (hp i).2.1]
    rw [hPower]
    rfl
  have hPoint : A p ∈ closedBall (0 : Fin n → ℂ) (K * X) :=
    mem_closedBall_zero_iff.mpr ((hApt p).trans (mul_le_mul_of_nonneg_left hAmp hK))
  rw [hEq, A.iteratedFDeriv_comp_right (hG m) p le_rfl]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m G (A p)‖ * ‖A‖ ^ m := by
      simpa using (iteratedFDeriv ℝ m G (A p)).norm_compContinuousLinearMap_le (fun _ => A)
    _ ≤ C m * (K * ((S j).modes.d : ℝ)) ^ m :=
      mul_le_mul (hC m (A p) hPoint) (pow_le_pow_left₀ (norm_nonneg _) hA _)
        (pow_nonneg (norm_nonneg _) _) (hC₀ _)

/-- The common fixed-probe profile applies to the entire coefficient
collar when the original labels and collar enlargement have a common
Fourier norm cap. -/
theorem regularHeatScheduled_multiplier_on_collar (S : ∀ j, Stage s j) (probe : Fin n → Amp)
    {e Q Δ : ℝ} (he : 0 < e)
    (hp : ∀ i, Annular (probe i) ∧ scalar (probe i) = probe i ∧ radialScalar (probe i)) :
    let T (j : ℕ) := stageWithNativeProbes (S j) (S 0) probe he hp
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
      ∀ j {a : ℝ} {U : Set (NativeAntiWickCoherent.MeshSpace (T j).modes)},
        (∀ w ∈ U, ‖w‖ ≤ Q) → 4 * a * ((T j).modes.d : ℝ) ≤ Δ →
        ∀ m p, p ∈ thickening (4 * a) (closure (NativeMeshInputSymbol.projectCoefficients (T j) '' U)) →
          ‖iteratedFDeriv ℝ m (regularHeatNativeMultiplier (T j)) p‖ ≤
            C m * ((∑ i, normAmp (probe i)) * ((S j).modes.d : ℝ)) ^ m := by
  intro T
  obtain ⟨C, hC₀, hC⟩ := regularHeatScheduled_multiplier_bounds S probe he (X := Q + Δ) hp
  refine ⟨C, hC₀, fun j a U hU hΔ m p hp => ?_⟩
  exact hC j m p ((regularHeatScheduled_projected_collar_norm (T j) hU p hp).trans (add_le_add le_rfl hΔ))

end QG.Scalar.Fields
