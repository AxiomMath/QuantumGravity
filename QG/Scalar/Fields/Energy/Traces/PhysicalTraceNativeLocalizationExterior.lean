import QG.Scalar.Fields.Energy.Traces.PhysicalTraceNativeLocalization

/-! The two separate annular margins give a common exterior neighborhood
for the installed and high-band branches of the local jet. -/

noncomputable section
open Filter MeasureTheory Metric Set ContinuousLinearMap
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry
open QG.Canonical.BH.FractionSymbol hiding probePower
open ScalarModel.BH (Schedule)
open private energyProbeRead energyProbeRead_norm probePower probePower_eq from
  QG.Scalar.Fields.Energy.Traces.PhysicalTraceInstalledExteriorWeight
open private translate_zero_amp from QG.Scalar.Geometry.Radial.Mesh.RadialNativePlacedTube

set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4096

variable {s : Schedule} {j : ℕ}

private abbrev E (s : Schedule) (j : ℕ) := SignedFreeNativeEnergy (s.band j)

private theorem nativeAnnular_uniform_lt (S : Stage s j) (z : E s j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ (w : E s j), w ∈ ball z ρ → ∀ (A : E s j →L[ℝ] E s j), ‖A‖ ≤ 2 →
        physicalTraceNativeAnnularPower S (A z) ≤ 3 * S.edge / 4 →
        physicalTraceNativeAnnularPower S (A w) < S.edge := by
  let V := Fin S.count × Bool → ℝ
  let L : E s j →L[ℝ] V := ContinuousLinearMap.pi (fun i => energyProbeRead S i 0)
  let p (v : V) := ∑ i, (v i) ^ 2
  have hp : Continuous p := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  have hPower (v : E s j) : physicalTraceNativeAnnularPower S v = p (L v) := by
    change physicalTraceNativeAnnularPower S v = probePower (energyProbeRead S) v 0
    rw [probePower_eq, translate_zero_amp]
    rfl
  let K := max 1 (2 * registeredTraceProbePrice S)
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hNorm (A : E s j →L[ℝ] E s j) (hA : ‖A‖ ≤ 2) (v : E s j) :
      ‖L (A v)‖ ≤ K * ‖v‖ := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hK.le (norm_nonneg _))).mpr
    intro i
    change ‖energyProbeRead S i 0 (A v)‖ ≤ _
    have hPrice := registeredTraceProbePrice_nonneg S
    refine (((energyProbeRead S i 0).le_opNorm _).trans <|
      mul_le_mul (energyProbeRead_norm S i 0)
        (le_of_opNorm_le _ hA v) (norm_nonneg _) hPrice).trans ?_
    rw [← mul_assoc, mul_comm (registeredTraceProbePrice S) 2]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  let M := K * (‖z‖ + 1)
  have hUniform := (isCompact_closedBall (0 : V) M).uniformContinuousOn_of_continuous hp.continuousOn
  obtain ⟨η, hη, hUniform⟩ := Metric.uniformContinuousOn_iff.mp hUniform (S.edge / 4)
    (div_pos S.edgePositive (by norm_num))
  let ρ := min 1 (η / K)
  have hρ : 0 < ρ := lt_min zero_lt_one (div_pos hη hK)
  have hρ₁ : ρ ≤ 1 := min_le_left _ _
  refine ⟨ρ, hρ, hρ₁, fun w hw A hA hz => ?_⟩
  have hw' : ‖w - z‖ < ρ := by simpa only [mem_ball, dist_eq_norm] using hw
  have hDiff : dist (L (A w)) (L (A z)) < η := by
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    exact (hNorm A hA (w - z)).trans_lt (by
      rw [mul_comm, ← lt_div_iff₀ hK]
      exact hw'.trans_le (min_le_right _ _))
  have hwM : L (A w) ∈ closedBall (0 : V) M := by
    apply mem_closedBall_zero_iff.mpr
    apply (hNorm A hA w).trans
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    calc
      ‖w‖ = ‖(w - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ ‖z‖ + 1 := by linarith only [hw'.le, hρ₁]
  have hzM : L (A z) ∈ closedBall (0 : V) M := by
    exact mem_closedBall_zero_iff.mpr <| (hNorm A hA z).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le)
  have he := hUniform _ hwM _ hzM hDiff
  rw [Real.dist_eq, abs_lt] at he
  rw [hPower] at hz ⊢
  linarith only [hz, he.2]

/-- The annular cutoff at the projected label kills the value and its
first derivative. The cutoff at the high-band label kills its value.
Both conclusions hold on a single neighborhood for every exterior translation. -/
theorem physicalTrace_nativeLocalizedCorrection_exterior_margin (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) (δ R : ℝ) (z : E s j)
    (hP : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceNativeAnnularPower (nativeRadialScalarStage S₀)
        (physicalTrace_installedMeshEnergy S₀ hb y z) ≤ 3 * (nativeRadialScalarStage S₀).edge / 4)
    (hB : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceNativeAnnularPower (nativeRadialScalarStage S₀)
        (physicalTrace_translateNativeEnergy (s.band j) y z) ≤ 3 * (nativeRadialScalarStage S₀).edge / 4) :
    let U := physicalTraceNativeLocalizedCorrection (nativeRadialScalarStage S₀)
      ((show (0 : ℝ) ≤ 2 by norm_num).trans hb) χ F H δ R
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ w ∈ ball z ρ, ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceRegisteredJetIntegrand S₀ hb U w y = 0 := by
  intro U
  let S := nativeRadialScalarStage S₀
  obtain ⟨ρ, hρ, hρ₁, hUniform⟩ := nativeAnnular_uniform_lt S z
  refine ⟨ρ, hρ, hρ₁, fun w hw y hy => ?_⟩
  let P := physicalTrace_installedMeshEnergy S₀ hb y
  let B := physicalTrace_translateNativeEnergy (s.band j) y
  have hPw := hUniform w hw P (physicalTrace_installedMeshEnergy_norm S₀ hb y) (hP y hy)
  have hBw := hUniform w hw B ((physicalTrace_translateNativeEnergy_norm _ y).trans (by norm_num)) (hB y hy)
  have hPzero : U =ᶠ[𝓝 (P w)] 0 := physicalTrace_nativeLocalizedCorrection_inactive S _ χ F H δ R hPw
  have hBzero : U (B w) = 0 :=
    (physicalTrace_nativeLocalizedCorrection_inactive S _ χ F H δ R hBw).eq_of_nhds
  have hPval : U (P w) = 0 := hPzero.eq_of_nhds
  have hPder := hPzero.fderiv_eq (𝕜 := ℝ)
  change physicalTrace_installedExteriorWeight S w y *
    (U (P w) + fderiv ℝ U (P w) ((B - P) w) - U (B w)) = 0
  simp only [hPval, hBzero, hPder, Pi.zero_def, fderiv_fun_const, zero_apply, add_zero, sub_zero, mul_zero]

/-- The original half-edge margins give the exterior germ. -/
theorem physicalTrace_nativeLocalizedCorrection_exterior (S₀ : Stage s j) (hb : 2 ≤ s.band j)
    (χ : ℝ → ℝ) (F H : E s j → ℝ) (δ R : ℝ) (z : E s j)
    (hP : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceNativeAnnularPower (nativeRadialScalarStage S₀)
        (physicalTrace_installedMeshEnergy S₀ hb y z) ≤ (nativeRadialScalarStage S₀).edge / 2)
    (hB : ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceNativeAnnularPower (nativeRadialScalarStage S₀)
        (physicalTrace_translateNativeEnergy (s.band j) y z) ≤ (nativeRadialScalarStage S₀).edge / 2) :
    let U := physicalTraceNativeLocalizedCorrection (nativeRadialScalarStage S₀)
      ((show (0 : ℝ) ≤ 2 by norm_num).trans hb) χ F H δ R
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ w ∈ ball z ρ, ∀ y ∉ closedBall (0 : Space3) (s.band j),
      physicalTraceRegisteredJetIntegrand S₀ hb U w y = 0 :=
  physicalTrace_nativeLocalizedCorrection_exterior_margin S₀ hb χ F H δ R z
    (fun y hy => (hP y hy).trans (by linarith [(nativeRadialScalarStage S₀).edgePositive]))
    (fun y hy => (hB y hy).trans (by linarith [(nativeRadialScalarStage S₀).edgePositive]))

end QG.Scalar.Fields
