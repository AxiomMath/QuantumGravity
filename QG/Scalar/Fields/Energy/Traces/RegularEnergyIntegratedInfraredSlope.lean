import QG.Scalar.Fields.Energy.Traces.RegularEnergyActivationRay
import QG.Scalar.Geometry.CalibrationNative.NativeIntegratedLowSlope

/-! The compact native fit on an infrared ray, with its physical
translation price expressed in scalar energy. -/

noncomputable section
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol QG.Scalar.Geometry
  NativeAntiWickCoherent NativeAperture NativeMeshInputSymbol NativeCoefficientPlacedCover
open ScalarModel.BH (Schedule units e₀)
open private stage_cutoff_nonnegative from QG.Scalar.Geometry.Radial.Mesh.RadialProbeProfiles
open private scalar_L2_eq_dist from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private stageTapered_smoothEnergy smooth_amplitude
  from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open private taperedNativeEnergy taperedNativeEnergy_affine
  from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy

set_option maxHeartbeats 1500000

/-- The native derivative inherits the retained slope price with the
original probe weight and the explicit floor of the same compact chart.
The cutoff plateaux give the weighted identity on a single real
neighbourhood for all translations. -/
theorem regularEnergyCompact_integrated_retained_slope_le {s : Schedule} {j : ℕ}
    (S : Stage s j) (b : Fits)
    (hMesh : ∀ u, Amplitude u → S.project u = nativeRadialPhysicalProject s j u)
    (F : Amp → ℝ) {z : Amp} (hz : Amplitude z)
    {U : Set (MeshSpace S.modes)} {a d H lower : ℝ} (ha : 0 < a) (hd : 0 < d) (hl : 0 < lower)
    (B : MeshSpace S.modes → ℝ) (hB : ContDiff ℝ 1 B) :
    let V := closure (projectCoefficients S '' {w ∈ U |
      S.edge < probePower S.probe (amplitude S (projectCoefficients S w))})
    let E := regularEnergyNativeFree S
    let Q := regularEnergyLocalQuotient S.probe S.cutoff F E
    (∀ w ∈ cthickening d U, projectCoefficients S w ∈ cthickening a V →
      B w = Q (amplitude S (projectCoefficients S w))) →
    (∀ w, probePower S.probe (amplitude S (projectCoefficients S w)) ≤ S.edge → B w = 0) →
    (∀ p ∈ V, lower ≤ regularEnergyNormalization S.probe S.cutoff (amplitude S p)) →
    (∀ x : Space3, S.edge < probePower S.probe (S.project (DS.translate x z)) →
      x ∈ closedBall 0 H ∧ label S.modes (DS.translate x z) ∈ U) →
    ∀ {v : Amp}, Amplitude v → ∀ {ρ : ℝ}, 0 ≤ ρ →
      (∀ k : Space3, ρ < ‖k‖ → v k = 0) →
      (∀ i k, ‖k‖ ≤ 4 * ρ → S.probe i k = 0) →
      let q (τ : ℝ) (x : Space3) := S.project (DS.translate x (z + τ • v))
      ((fun τ : ℝ => b.energy j (z + τ • v)) =ᶠ[𝓝 0]
        fun τ => regularNativeEnergySymbol S.probe E Q S.project (z + τ • v)) →
      ∀ {K : ℝ}, 0 ≤ K →
      (∀ x, S.edge < probePower S.probe (S.project (DS.translate x z)) →
        |deriv (fun τ => F (q τ x) - E (q τ x)) 0| ≤ K) →
      ∃ g : ℝ, HasDerivAt (fun τ : ℝ => b.energy j (z + τ • v)) g 0 ∧
        |g - deriv (fun τ : ℝ => E (z + τ • v)) 0| ≤
          K / (S.edge ^ 2 * lower) * (∫ x : Space3, probePower S.probe (DS.translate x z) ^ 2) := by
  intro V E Q hAgree hZero hFloor hBase v hv ρ hρ hLow hProbe q hSigned K hK hLocal
  have hValidRay (τ : ℝ) : Amplitude (z + τ • v) :=
    amplitude_add hz (amplitude_smul (τ : ℂ) hv)
  have hClose {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ τ : ℝ in 𝓝 0, Amplitude (z + τ • v) ∧
        lpNorm (fun k => (z + τ • v) k sc - z k sc) 2 volume < δ := by
    let f (τ : ℝ) := ampLp (scalar (z + τ • v))
    have hF (τ : ℝ) : f τ = ampLp (scalar z) + τ • ampLp (scalar v) := by
      have hSc : scalar (z + τ • v) = scalar z + (τ : ℂ) • scalar v := by
        funext k p
        cases p <;> simp [scalar]
      change ampLp (scalar (z + τ • v)) = _
      rw [hSc, ampLp_add (amplitude_scalar_part hz)
        (amplitude_smul _ (amplitude_scalar_part hv)), ampLp_smul _ (amplitude_scalar_part hv)]
      rfl
    have hCont : Continuous f := by
      rw [show f = (fun τ : ℝ => ampLp (scalar z) + τ • ampLp (scalar v)) from funext hF]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have hDist (τ : ℝ) := scalar_L2_eq_dist (hValidRay τ) hz
    filter_upwards [hCont.continuousAt (x := (0 : ℝ)).eventually (ball_mem_nhds (f 0) hδ)]
      with τ hτ
    refine ⟨hValidRay τ, ?_⟩
    rw [← hDist τ]
    simpa only [f, zero_smul, add_zero, mem_ball] using hτ
  have hFree : ContDiffAt ℝ 1 (fun τ : ℝ => E (z + τ • v)) 0 := by
    let e := taperedNativeEnergy S z
    let w := taperedNativeEnergy S v
    have hE : Amplitude e := smooth_amplitude (stageTapered_smoothEnergy S hz)
    have hW : Amplitude w := smooth_amplitude (stageTapered_smoothEnergy S hv)
    have hEq (τ : ℝ) : E (z + τ • v) = ‖ampLp e + τ • ampLp w‖ ^ 2 := by
      change e₀ (taperedNativeEnergy S (z + τ • v)) = _
      rw [taperedNativeEnergy_affine, e₀]
      change normAmp (e + (τ : ℂ) • w) ^ 2 = _
      rw [← ampLp_norm
        (amplitude_add hE (amplitude_smul (τ : ℂ) hW)), ampLp_add hE
        (amplitude_smul (τ : ℂ) hW), ampLp_smul _ hW]
      rfl
    simp_rw [hEq]
    exact ((contDiff_norm_sq ℝ).comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  let line (p : ℝ × Space3) : (Fin 1 → ℝ) × Space3 := (fun _ => p.1, p.2)
  have hLine : ContDiff ℝ 1 line := (contDiff_pi.mpr fun _ => contDiff_fst).prodMk contDiff_snd
  have hPower : ContDiff ℝ 1 (fun p : ℝ × Space3 =>
      regularEnergyProbePower S.probe (DS.translate p.2 (z + p.1 • v))) := by
    have h := (NativeProbeRegularity.affine_outerPower_contDiff S hz (n := 1)
      (v := fun _ => v) (fun _ => hv) 1).comp hLine
    simpa only [NativeStageDifferentiation.outerPower, Function.comp_def, line, Fin.sum_univ_one, Nat.cast_one,
      regularEnergyProbePower_eq_stage] using h
  have hLabel : ContDiff ℝ 1 (fun p : ℝ × Space3 =>
      label S.modes (DS.translate p.2 (z + p.1 • v))) := by
    have h := (affine_label_contDiff S hz (n := 1) (v := fun _ => v) (fun _ => hv) 1).comp hLine
    simpa only [Function.comp_def, line, Fin.sum_univ_one, Nat.cast_one] using h
  have hExt : ∀ᶠ τ : ℝ in 𝓝 0, ∀ x : Space3,
      let u := DS.translate x (z + τ • v)
      let P := regularEnergyProbePower S.probe u
      P ^ 2 * B (label S.modes u) = P ^ 2 * Q (S.project u) := by
    have hSmall : ∀ᶠ τ : ℝ in 𝓝 0, |τ| * normAmp v < min a d :=
      (continuous_abs.mul continuous_const).continuousAt.eventually_lt_const (show |(0 : ℝ)| * normAmp v < min a d by
        simpa only [abs_zero, zero_mul] using lt_min ha hd)
    filter_upwards [hSmall] with τ hτ
    exact (regularEnergyCompact_weighted_retained_ray_of_budget
      S hMesh F B hz hv hLow hProbe hAgree hZero hBase τ hτ.le).1
  obtain ⟨R, hDerivative⟩ := regularNativeEnergySymbol_low_retained_hasDerivAt S b hMesh F
    hz hv hρ hLow hProbe B hB
    (fun p hp => hZero p (by
      rw [regularEnergyMeshLocal_eq_comp] at hp
      change regularEnergyProbePower S.probe (amplitude S (projectCoefficients S p)) ≤ S.edge at hp
      rwa [regularEnergyProbePower_eq_stage] at hp))
    (fun δ hδ => by simpa only [zero_smul, add_zero] using hClose hδ) hFree hPower hLabel hExt hSigned
  let P (x : Space3) := probePower S.probe (DS.translate x z) ^ 2
  let u (x : Space3) := S.project (DS.translate x z)
  let A (x : Space3) := probePower S.probe (u x)
  let N (x : Space3) := regularEnergyNormalization S.probe S.cutoff (u x)
  let W (x : Space3) := P x * (S.cutoff (A x) / (A x)^2) / N x
  let L (x : Space3) := deriv (fun τ => F (q τ x) - E (q τ x)) 0
  let M := K / (S.edge ^ 2 * lower)
  have hDen : 0 < S.edge ^ 2 * lower := mul_pos (sq_pos_of_pos S.edgePositive) hl
  have hM : 0 ≤ M := div_nonneg hK hDen.le
  have hP : Integrable P := NativeProbeRegularity.integrable_native_probe_square S hz
  have hPoint (x : Space3) : ‖W x * L x‖ ≤ M * P x := by
    by_cases hx : S.edge < A x
    · have hp : projectCoefficients S (label S.modes (DS.translate x z)) ∈ V :=
        subset_closure ⟨_, ⟨(hBase x hx).2, hx⟩, rfl⟩
      have hn : lower ≤ N x := hFloor _ hp
      have hA := S.edgePositive.trans hx
      have hN := hl.trans_le hn
      have hCut := stage_cutoff_nonnegative S (A x)
      have hCut₁ : S.cutoff (A x) ≤ 1 := by
        have h := S.cutoffStep.2.2.1 (le_max_left (A x) (2 * S.edge))
        rwa [S.cutoffStep.2.2.2.2 _ (le_max_right (A x) (2 * S.edge))] at h
      have hLower : S.edge ^ 2 * lower ≤ (A x)^2 * N x :=
        mul_le_mul (pow_le_pow_left₀ S.edgePositive.le hx.le 2) hn hl.le (sq_nonneg _)
      change ‖(P x * (S.cutoff (A x) / (A x)^2) / N x) * L x‖ ≤ M * P x
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg
        (div_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hCut (sq_nonneg _))) hN.le)]
      calc
        _ = (S.cutoff (A x) * |L x| / ((A x)^2 * N x)) * P x := by ring
        _ ≤ (K / ((A x)^2 * N x)) * P x :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
            ((mul_le_of_le_one_left (abs_nonneg _) hCut₁).trans (hLocal x hx))
            (mul_nonneg (sq_nonneg _) hN.le)) (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hK hDen hLower) (sq_nonneg _)
    · have hOff := S.cutoffStep.2.2.2.1 _ (le_of_not_gt hx)
      simp only [W, hOff, zero_div, mul_zero, zero_mul, norm_zero]
      exact mul_nonneg hM (sq_nonneg _)
  have hPrice : |∫ x in closedBall (0 : Space3) R, W x * L x| ≤ M * ∫ x : Space3, P x := by
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x in closedBall (0 : Space3) R, M * P x :=
        norm_integral_le_of_norm_le (hP.const_mul M).integrableOn (.of_forall hPoint)
      _ ≤ ∫ x : Space3, M * P x :=
        setIntegral_le_integral (hP.const_mul M) (.of_forall fun _ => mul_nonneg hM (sq_nonneg _))
      _ = _ := integral_const_mul M _
  have hD : HasDerivAt (fun τ : ℝ => b.energy j (z + τ • v))
      (deriv (fun τ : ℝ => E (z + τ • v)) 0 + ∫ x in closedBall (0 : Space3) R, W x * L x) 0 := by
    simpa only [Function.comp_def, zero_smul, add_zero, regularEnergyProbePower_eq_stage] using hDerivative
  exact ⟨_, hD, by simpa only [add_sub_cancel_left] using hPrice⟩

end QG.Scalar.Fields
