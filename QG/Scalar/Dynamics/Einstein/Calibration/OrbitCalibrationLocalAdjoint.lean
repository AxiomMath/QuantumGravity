import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

/-! Strong convergence of the localized adjoint on a fixed annulus, and the
resulting uniform estimate on the open slot against a fixed functional. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private orbit_calibration_cut_adjoint orbit_calibration_cut_cut orbit_calibration_cut_localizer from
  QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationLocalDual

open private dual_vector from QG.Scalar.Fields.Operators.LabelDual

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

private theorem calibration_adjoint_contracts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (K : E →L[ℝ] E) (hK : ‖K‖ ≤ 1) (y : E) :
    ‖K.adjoint y‖ ≤ ‖y‖ := by
  refine (K.adjoint.le_opNorm y).trans ?_
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact mul_le_of_le_one_left (norm_nonneg y) hK

/-- The adjoint of the localized plane leg converges strongly to the
same annular projection at every fixed centre. -/
theorem orbit_calibration_localizer_adjoint_tendsto {s : ℝ} (hs : 0 < s) (p : Space3)
    (g : screenSpace) :
    Tendsto (fun ℓ : ℝ => (orbitCalibrationLocalizer s ℓ p).adjoint g) atTop
      (𝓝 (orbitCalibrationAnnularCut s g)) := by
  let P := orbitCalibrationAnnularCut s
  let K (ℓ : ℝ) := orbitCalibrationLocalizer s ℓ p
  let y := P g
  have hPAdj : P.adjoint = P := orbit_calibration_cut_adjoint s
  have hSupport (ℓ : ℝ) (x : screenSpace) : P (K ℓ x) = K ℓ x :=
    orbit_calibration_cut_localizer s ℓ p x
  have hRestrict (ℓ : ℝ) : (K ℓ).adjoint g = (K ℓ).adjoint y := by
    apply ext_inner_right ℝ
    intro x
    calc
      ⟪(K ℓ).adjoint g,x⟫_ℝ = ⟪g,K ℓ x⟫_ℝ := (K ℓ).adjoint_inner_left x g
      _ = ⟪g,P (K ℓ x)⟫_ℝ := congrArg (fun v : screenSpace => ⟪g,v⟫_ℝ) (hSupport ℓ x).symm
      _ = ⟪P.adjoint g,K ℓ x⟫_ℝ := (P.adjoint_inner_left (K ℓ x) g).symm
      _ = ⟪y,K ℓ x⟫_ℝ := congrArg
        (fun Q : screenSpace →L[ℝ] screenSpace => ⟪Q g,K ℓ x⟫_ℝ) hPAdj
      _ = ⟪(K ℓ).adjoint y,x⟫_ℝ := ((K ℓ).adjoint_inner_left x y).symm
  have hNorm (ℓ : ℝ) : ‖(K ℓ).adjoint y‖ ≤ ‖y‖ :=
    calibration_adjoint_contracts (K ℓ) (orbit_calibration_localizer_norm s ℓ p) y
  have hSq (ℓ : ℝ) : ‖(K ℓ).adjoint g - y‖ ^ 2 ≤ 2 * (‖y‖ ^ 2 - ⟪y,K ℓ y⟫_ℝ) := calc
    _ = ‖(K ℓ).adjoint y - y‖ ^ 2 :=
      congrArg (fun v : screenSpace => ‖v-y‖ ^ 2) (hRestrict ℓ)
    _ = ‖(K ℓ).adjoint y‖ ^ 2 - 2 * ⟪(K ℓ).adjoint y,y⟫_ℝ + ‖y‖ ^ 2 :=
      norm_sub_sq_real _ _
    _ ≤ ‖y‖ ^ 2 - 2 * ⟪(K ℓ).adjoint y,y⟫_ℝ + ‖y‖ ^ 2 :=
      add_le_add (sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) (hNorm ℓ) 2) _) le_rfl
    _ = 2 * (‖y‖ ^ 2 - ⟪y,K ℓ y⟫_ℝ) := by
      have hArith (a b : ℝ) : a - 2 * b + a = 2 * (a - b) := by ring
      exact (congrArg (fun b : ℝ => ‖y‖ ^ 2 - 2 * b + ‖y‖ ^ 2)
        ((K ℓ).adjoint_inner_left y y)).trans (hArith _ _)
  have hStrong : Tendsto (fun ℓ : ℝ => K ℓ y) atTop (𝓝 y) := by
    have hFix : P y = y := orbit_calibration_cut_cut s g
    exact (congrArg (fun v : screenSpace => Tendsto (fun ℓ : ℝ => K ℓ y) atTop (𝓝 v)) hFix).mp
      (orbit_calibration_localizer_tendsto hs p y)
  have hInner : Tendsto (fun ℓ : ℝ => ⟪y,K ℓ y⟫_ℝ) atTop (𝓝 (‖y‖ ^ 2)) := by
    have h := ((innerSL ℝ y).continuous.tendsto y).comp hStrong
    change Tendsto (fun ℓ : ℝ => ⟪y,K ℓ y⟫_ℝ) atTop (𝓝 ⟪y,y⟫_ℝ) at h
    rw [real_inner_self_eq_norm_sq] at h
    exact h
  have hGap : Tendsto (fun ℓ : ℝ => 2 * (‖y‖ ^ 2 - ⟪y,K ℓ y⟫_ℝ)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ => ‖y‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := tendsto_const_nhds
    simpa only [sub_self, mul_zero] using (hc.sub hInner).const_mul (2 : ℝ)
  have hSqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hGap
  rw [Real.sqrt_zero] at hSqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun ℓ => Real.le_sqrt_of_sq_le (hSq ℓ)) hSqrt

/-- At a fixed radius and centre, the localized and projected outputs have
uniformly close values under any fixed continuous real functional, with
error proportional to the physical norm of the input. -/
theorem orbit_calibration_local_dual_uniform {s : ℝ} (hs : 0 < s) (p : Space3)
    (f : screenSpace →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ℓ : ℝ in atTop, ∀ (z : Amp) (_hz : Amplitude z)
      (h₁ : Amplitude (trialLocalizedWave (patch ℓ) (responseCalibrationChi s)
        (responseCalibrationChi s) p z)) (h₂ : Amplitude (weightAmp (responseCalibrationChi s) z)),
      |f (orbitPoint h₁) - f (orbitPoint h₂)| ≤ ε * normAmp z := by
  obtain ⟨g, _, hf⟩ := dual_vector (E := ↥screenSpace) f
  have ht := Metric.tendsto_nhds.mp (orbit_calibration_localizer_adjoint_tendsto hs p g) ε hε
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with ℓ hClose hℓ
  intro z hz h₁ h₂
  let P := orbitCalibrationAnnularCut s
  let K := orbitCalibrationLocalizer s ℓ p
  change dist (K.adjoint g) (P g) < ε at hClose
  rw [dist_eq_norm] at hClose
  let x := orbitPoint hz
  have hK : K x = orbitPoint h₁ := orbit_calibration_localizer_apply s hℓ p hz h₁
  have hP : P x = orbitPoint h₂ := orbit_calibration_cut_apply s hz h₂
  have hLeft : f (orbitPoint h₁) = ⟪K.adjoint g,x⟫_ℝ :=
    (congrArg (fun v : screenSpace => f v) hK.symm).trans
      ((hf (K x)).symm.trans (K.adjoint_inner_left x g).symm)
  have hRight : f (orbitPoint h₂) = ⟪P g,x⟫_ℝ := calc
    _ = f (P x) := congrArg (fun v : screenSpace => f v) hP.symm
    _ = ⟪g,P x⟫_ℝ := (hf (P x)).symm
    _ = ⟪P.adjoint g,x⟫_ℝ := (P.adjoint_inner_left x g).symm
    _ = ⟪P g,x⟫_ℝ := congrArg
      (fun Q : screenSpace →L[ℝ] screenSpace => ⟪Q g,x⟫_ℝ) (orbit_calibration_cut_adjoint s)
  have hEq : f (orbitPoint h₁) - f (orbitPoint h₂) = ⟪K.adjoint g - P g,x⟫_ℝ :=
    (congrArg₂ (fun a b : ℝ => a - b) hLeft hRight).trans (inner_sub_left _ _ _).symm
  calc
    _ = |⟪K.adjoint g - P g,x⟫_ℝ| := congrArg abs hEq
    _ ≤ ‖K.adjoint g - P g‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hClose.le (norm_nonneg _)
    _ = _ := congrArg (ε * ·) (orbit_point_norm hz)

end QG.Scalar.Dynamics.Einstein
